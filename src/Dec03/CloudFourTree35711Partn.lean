import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35711
def cn000 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨28746626305256960,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5894961873172736,[12, 0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10912085068210688,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16654968871568640,[9, 5, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2202766540838144,[1, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2309004325350144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5337181053530624,[4, 12, 0, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(6189958033024885,7074237752028440),(15978218661056259,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn00 : WormCoverage.split cn00.box 2 (6189958033024885) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 2 (6189958033024885) splitn00 arean000 arean001
def cn01 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9149062643003164,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨28746626305256960,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5894961873172736,[12, 0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10912085068210688,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16654968871568640,[9, 5, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2202766540838144,[1, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2309004325350144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5337181053530624,[4, 12, 0, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-9149062643003164) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-9149062643003164) splitn0 arean00 arean01
def cn1 : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨28746626305256960,[12, 0, 9, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5894961873172736,[12, 0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10912085068210688,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨16654968871568640,[9, 5, 1, 11, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2202766540838144,[1, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2309004325350144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5337181053530624,[4, 12, 0, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35711,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-6996342021120067) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-6996342021120067) splitn arean0 arean1
end FifthStrict.CloudFourTree35711
