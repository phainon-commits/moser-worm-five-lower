import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14175
def cn00 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨3919690785974530,[0, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7307301019756002,[0, 5, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨49217327895400830,[5, 1, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨11613274336796572,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(85775132743344838,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 1 (85775132743344838) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 1 (85775132743344838) splitn0 arean00 arean01
def cn10 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(84890853024341283,85775132743344838),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨3814233344178518,[0, 5, 1, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14987604932457607,[0, 5, 10, 1, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2543131476626758,[0, 2, 10, 1, 7, 12]⟩,.terminal⟩,⟨⟨204163087030670,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3095099708601501,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10333087375730916,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨37080274113301963,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(85775132743344838,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨14175,[(61310060517579817,61858469574247367),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (85775132743344838) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (85775132743344838) splitn1 arean10 arean11
def cn : Cut := ⟨14175,[(61310060517579817,61858469574247367),(84890853024341283,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2379734694199868) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2379734694199868) splitn arean0 arean1
end FifthStrict.CloudFourTree14175
