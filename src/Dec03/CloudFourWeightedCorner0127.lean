import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0127
def c29508 : Cut := ⟨29508,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f29508 : AnnotatedLeaf := [⟨⟨24601248464669174,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39348249920100003,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5583641721079412,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2524453932079345,[2, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29508 : CornerProof.Search := (.branch (2,3) .done .done)
def c29511 : Cut := ⟨29511,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f29511 : AnnotatedLeaf := [⟨⟨23758613468931722,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23419204258332757,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24500850066936227,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨378926243727228,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29511 : CornerProof.Search := (.branch (2,0) .done .done)
def c29522 : Cut := ⟨29522,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f29522 : AnnotatedLeaf := [⟨⟨23758613468931722,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23419204258332757,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24500850066936227,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨378926243727228,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29522 : CornerProof.Search := (.branch (2,0) .done .done)
def c29532 : Cut := ⟨29532,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f29532 : AnnotatedLeaf := [⟨⟨24375280029106687,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15892830691344492,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15842028790511060,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15947454526965695,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t29532 : CornerProof.Search := (.branch (0,3) .done .done)
def c29566 : Cut := ⟨29566,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,0),(-4305441243766195,-3767261088295421),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29566 : AnnotatedLeaf := [⟨⟨5158896503640589,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20286276162939584,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5138407503236656,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨41474013868111105,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29566 : CornerProof.Search := (.branch (1,3) .done .done)
def c29573 : Cut := ⟨29573,[(58951981266903670,61310060517579817),(332489174345336692,333373454064340247),(1768559438007110,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-11218749272656524,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f29573 : AnnotatedLeaf := [⟨⟨22499087558045948,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16723448377652476,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8739817878733026,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24095240223496484,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t29573 : CornerProof.Search := (.branch (1,1) .done .done)
def c29616 : Cut := ⟨29616,[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(0,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f29616 : AnnotatedLeaf := [⟨⟨30187424883676465,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15688007196464464,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24159885036662948,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2022276921124057,[9, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t29616 : CornerProof.Search := (.branch (2,0) .done .done)
def c29623 : Cut := ⟨29623,[(9432317002704587,14148475504056880),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-3229080932824647,-2152720621883098)]⟩
def f29623 : AnnotatedLeaf := [⟨⟨31769966374016395,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨1596854362301277,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26955839517113437,[2, 7, 10, 1, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨11734933784496825,[2, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t29623 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c29508,c29511,c29522,c29532,c29566,c29573,c29616,c29623]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29508,t29508,c29508.box),(f29511,t29511,c29511.box),(f29522,t29522,c29522.box),(f29532,t29532,c29532.box),(f29566,t29566,c29566.box),(f29573,t29573,c29573.box),(f29616,t29616,c29616.box),(f29623,t29623,c29623.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29508 : FifthStrict.CornerKernel.rawCheck f29508 t29508 c29508.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29508 : StrictCut c29508 := physical c29508 f29508 t29508 check29508
theorem check29511 : FifthStrict.CornerKernel.rawCheck f29511 t29511 c29511.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29511 : StrictCut c29511 := physical c29511 f29511 t29511 check29511
theorem check29522 : FifthStrict.CornerKernel.rawCheck f29522 t29522 c29522.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29522 : StrictCut c29522 := physical c29522 f29522 t29522 check29522
theorem check29532 : FifthStrict.CornerKernel.rawCheck f29532 t29532 c29532.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29532 : StrictCut c29532 := physical c29532 f29532 t29532 check29532
theorem check29566 : FifthStrict.CornerKernel.rawCheck f29566 t29566 c29566.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29566 : StrictCut c29566 := physical c29566 f29566 t29566 check29566
theorem check29573 : FifthStrict.CornerKernel.rawCheck f29573 t29573 c29573.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29573 : StrictCut c29573 := physical c29573 f29573 t29573 check29573
theorem check29616 : FifthStrict.CornerKernel.rawCheck f29616 t29616 c29616.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29616 : StrictCut c29616 := physical c29616 f29616 t29616 check29616
theorem check29623 : FifthStrict.CornerKernel.rawCheck f29623 t29623 c29623.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29623 : StrictCut c29623 := physical c29623 f29623 t29623 check29623
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29508
  · exact area29511
  · exact area29522
  · exact area29532
  · exact area29566
  · exact area29573
  · exact area29616
  · exact area29623
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0127
