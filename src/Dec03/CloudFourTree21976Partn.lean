import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21976
def cn0 : Cut := ⟨21976,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨30924234751474143,[0, 5, 12, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21644010137614571,[11, 5, 12, 1, 7]⟩,.terminal⟩,⟨⟨11718665845894040,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨7770683302945180,[0, 5, 3, 4, 10]⟩,.terminal⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21976,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4594179049495121,[0, 11, 5, 3, 7]⟩,.terminal⟩,⟨⟨2750440886443500,[0, 5, 12, 3, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20454287882983832,[5, 12, 1, 7, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨44258686219005482,[0, 5, 1, 7, 10]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21976,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
theorem splitn : WormCoverage.split cn.box 2 (219301370312881648) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (219301370312881648) splitn arean0 arean1
end FifthStrict.CloudFourTree21976
