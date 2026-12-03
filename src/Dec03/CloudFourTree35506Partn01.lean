import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35506
def cn0100 : Cut := ⟨35506,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0100 : AnnotatedLeaf := [⟨⟨4197230697474774,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5856545951382415,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12460841626546940,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9689812228162141,[0, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14210578856736233,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25642584677625430,[0, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def tn0100 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) (.branch (1,0) .done .done)))
theorem checkn0100 : CornerKernel.rawCheck fn0100 tn0100 cn0100.box = true := by decide +kernel
theorem arean0100 : StrictCut cn0100 := physical cn0100 fn0100 tn0100 checkn0100
def cn0101 : Cut := ⟨35506,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0101 : AnnotatedLeaf := [⟨⟨10111347135671386,[0, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1603735646359117,[0, 5, 1, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3474625471132199,[0, 9, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25688315741451225,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30439068737031359,[5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨740501306282647,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn0101 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,1) (.branch (2,1) .done .done) .done) (.branch (2,1) .done (.branch (1,0) .done .done))) .done)))
theorem checkn0101 : CornerKernel.rawCheck fn0101 tn0101 cn0101.box = true := by decide +kernel
theorem arean0101 : StrictCut cn0101 := physical cn0101 fn0101 tn0101 checkn0101
def cn010 : Cut := ⟨35506,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn010 : WormCoverage.split cn010.box 5 (2719696793371278) = some (cn0100.box,cn0101.box) := by decide +kernel
theorem arean010 : StrictCut cn010 :=
  CloudFourSplit.join cn010 cn0100 cn0101 5 (2719696793371278) splitn010 arean0100 arean0101
def cn011 : Cut := ⟨35506,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨19929820864119227,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2772251927525247,[0, 9, 8, 2, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12481485983123619,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨10017557403617183,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26856477859542658,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (2,1) .done (.branch (1,1) .done .done)) (.branch (1,1) (.branch (1,3) .done .done) .done)) .done))
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨35506,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 3 (13598483966856391) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 3 (13598483966856391) splitn01 arean010 arean011
end FifthStrict.CloudFourTree35506
