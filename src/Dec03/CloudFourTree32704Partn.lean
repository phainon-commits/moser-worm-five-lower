import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32704
def cn0 : Cut := ⟨32704,[(58951981266903670,60131020892241743),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨20985148046779115,[0, 2, 10, 3, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨20931630223222317,[0, 2, 1, 3, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30140815767926502,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨32704,[(58951981266903670,60131020892241743),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(6799241983428195,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨42121334004629248,[0, 2, 3, 4, 6]⟩,.terminal⟩,⟨⟨29936260033298688,[0, 2, 8, 3, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32704,[(58951981266903670,60131020892241743),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6799241983428195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6799241983428195) splitn arean0 arean1
end FifthStrict.CloudFourTree32704
