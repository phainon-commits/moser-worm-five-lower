import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21993
def cn0 : Cut := ⟨21993,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨6879238703033237,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2272323978195071,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6472298628850810,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22459723359114156,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10646702561398280,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23327306807336380,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨21993,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10997305846834034,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22254795885125931,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8355089629970384,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30450402675997585,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨21993,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 3 (4079545190056917) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (4079545190056917) splitn arean0 arean1
end FifthStrict.CloudFourTree21993
