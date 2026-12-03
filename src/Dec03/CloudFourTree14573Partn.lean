import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14573
def cn0 : Cut := ⟨14573,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27275579085482496,[6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23121683740113664,[12, 0, 9, 7, 2, 8, 10, 1, 11, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8962346005467136,[9, 2, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5844410669535232,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4498636983352064,[6, 12, 0, 9, 7, 2, 8, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2354937553977344,[6, 12, 0, 9, 7, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14573,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14573,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-9149062643003164),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-1614540466412324) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-1614540466412324) splitn arean0 arean1
end FifthStrict.CloudFourTree14573
