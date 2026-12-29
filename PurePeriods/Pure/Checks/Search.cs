using System;
using System.Numerics;
public class PureSearch {
 int n,cap; int[] a,b,del,dx;int len;long pure,nt,hit;
 static int mx(int m)=>BitOperations.TrailingZeroCount((uint)~m);
 static int pos(int l,int i,int v)=> (l*4+i-v);
 bool across(int[] x,int[] y,int k,int d,int v) {
   for(int j=0;j<4;j++){
     if(j-v<0||j-v>3)continue;
     if(x[k*4+j]==y[d*4+j-v])return false;
   }
   return true;
 }
 bool changed(int dz,int vz){
   nt++;bool change=false;
   for(int i=0;i<n;i++)
    for(int j=0;j<4;j++){
      int bits=j>0?1<<b[4*i+j-1]:0;
      for(int k=0;k<len;k++){
         int d=del[k],v=dx[k];
         if(i>=d && j-v>=0 && j-v<4)bits|=1<<b[pos(i-d,j,v)];
      }
      if(i+dz<n&&j-vz>=0&&j-vz<4)bits|=1<<a[pos(i+dz,j,vz)];
      int h=mx(bits);
      b[4*i+j]=h;
      if(h!=a[4*i+j])change=true;
    }
   if(!change)return false;
   for(int i=0;i<n;i++){
      int l=(i+dz)%n;
      if(!across(a,b,i,l,vz)||!across(b,a,i,l,vz)||!across(b,b,i,l,vz))return false;
      for(int k=0;k<len;k++){
        int d=del[k],v=dx[k];if(i>=d)continue;
        l=n+i-d;
        if(!across(a,b,i,l,v)||!across(b,a,i,l,v)||!across(b,b,i,l,v))return false;
      }
   }
   return true;
 }
 void verify(){
   pure++;
   for(int dz=0;dz<=n;dz++)
    for(int vz=-2;vz<=2;vz++){
      if(vz==0||dz==0&&vz>0||dz==n)continue;
      bool yes=false,bad=false;
      for(int i=0;i<n;i++)
       if(!across(a,a,i,(i+dz)%n,vz)){
         if(i+dz>=n){bad=true;break;}yes=true;
       }
      if(bad||!yes)continue;
      if(changed(dz,vz)){
        hit++;
        if(hit<=8){
          string s="B="+n+" fixed ";
          for(int k=0;k<len;k++)s+=(13*del[k]+2*dx[k])+",";
          Console.WriteLine(s+" var "+(2*vz-13*dz)+" A="+string.Join("",a)+" B="+string.Join("",b));
        }
      }
    }
 }
 bool valid(int i,int d,int v){
    return (i<d||across(a,a,i,i-d,v)) && (i+d<n||across(a,a,i,i+d-n,-v));
 }
 bool place(int i){
    for(int j=0;j<4;j++){
      int bits=j>0?1<<a[4*i+j-1]:0;
      for(int k=0;k<len;k++){
         int d=del[k],v=dx[k];
         if(i>=d && j-v>=0 && j-v<4)bits|=1<<a[pos(i-d,j,v)];
      }
      a[4*i+j]=mx(bits);
    }
    for(int k=0;k<len;k++)if(!valid(i,del[k],dx[k]))return false;
    return true;
 }
 void dfs(int i,int j) {
    if(i==n){verify();return;}
    if(j==4 || len>=cap){
      if(place(i))dfs(i+1,0);
      return;
    }
    dfs(i,j+1);
    int v=j<2?j-2:j-1;
    for(int r=n-i;r<i;r++)if(!across(a,a,r,r+i-n,-v))return;
    del[len]=i;dx[len++]=v;dfs(i,j+1);len--;
 }
 public static void Run(int lo,int hi,int cap){
   for(int n=lo;n<=hi;n++){
      var s=new PureSearch{a=new int[4*n],b=new int[4*n],del=new int[4*n],dx=new int[4*n],n=n,cap=cap};
      s.place(0);s.dfs(1,0);
      Console.WriteLine("L "+n+" pure "+s.pure+" trials "+s.nt+" hit "+s.hit);
      if(s.hit>0)break;
   }
 }
}
