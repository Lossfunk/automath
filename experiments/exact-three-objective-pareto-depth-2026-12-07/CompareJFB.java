import java.nio.file.*;
import java.util.*;
import ru.ifmo.nds.*;
class CompareJFB {
  public static void main(String... args) throws Exception {
      String[] methods = {"getVanEmdeBoasHybridENSImplementation","getRedBlackTreeSweepHybridENSImplementation"};
      for (String file: args) {
        var lines = Files.readAllLines(Path.of(file));
        int n=lines.size();double[][] x = new double[n][3];int[] want=new int[n], got=new int[n];
        for(int i=0;i<n;i++){
          var s=lines.get(i).split(",");
          for(int j=0;j<3;j++)x[i][j]=Double.parseDouble(s[j]);
          want[i]=Integer.parseInt(s[3]);
        }
        for(String m:methods) {
          NonDominatedSortingFactory f;
          try {
            f = (NonDominatedSortingFactory) JensenFortinBuzdalov.class.getMethod(m).invoke(null);
          } catch(NoSuchMethodException e) {
            f = (NonDominatedSortingFactory) JensenFortinBuzdalov.class.getMethod(m,int.class).invoke(null,1);
          }
          var sorter=f.getInstance(n,3);
          for(int i=0;i<40;i++)sorter.sort(x,got);
          double[] t=new double[11];for(int k=0;k<t.length;k++) {
             long start=System.nanoTime();sorter.sort(x,got);t[k]=(System.nanoTime()-start)/1e6;
             if (!Arrays.equals(want,got)) throw new RuntimeException(m+" result differs");
          }
          Arrays.sort(t);
          System.out.println(file+" "+m+" steady-state median ms "+t[5]+" all ranks exact");
        }
      }
  }
}
