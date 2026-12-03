import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35562
def cn0 : Cut := ⟨35562,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 5, 12]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35562,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨15227545335504049,[0, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13003150898328870,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24737270792301037,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19089627011793978,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35562,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(10878787173485113,16318180760227669),(-6458161865649292,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35562
