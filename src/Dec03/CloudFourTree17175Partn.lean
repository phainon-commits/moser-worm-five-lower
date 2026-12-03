import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17175
def cn0 : Cut := ⟨17175,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨22972787479895041,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨7464986382171457,[9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18938557329144740,[2, 10, 1, 4, 7, 9]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13680555837083334,[2, 5, 1, 4, 7, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨9000707009633362,[9, 8, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨17175,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨22972787479895041,[4, 0, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨7464986382171457,[9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18938557329144740,[2, 10, 1, 4, 7, 9]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13680555837083334,[2, 5, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9000707009633362,[9, 8, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨17175,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨31163287151104477,[4, 0, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨10126481795484599,[9, 2, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18558091407534070,[2, 5, 1, 4, 7, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12209733683804787,[9, 8, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨17175,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-13598483966856393) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-13598483966856393) splitn1 arean10 arean11
def cn : Cut := ⟨17175,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree17175
