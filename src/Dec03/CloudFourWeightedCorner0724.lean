import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0724
def c31285 : Cut := ⟨31285,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8271524366107006,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31285 : AnnotatedLeaf := [⟨⟨51086710419421826,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨2001679474041097,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨15061239290768273,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨3907964853696738,[2, 7, 1, 5, 0]⟩,.terminal⟩]
def t31285 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done)
def c31290 : Cut := ⟨31290,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31290 : AnnotatedLeaf := [⟨⟨33702526003773423,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6590021792951574,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7871952909362849,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23893093331840088,[0, 6, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t31290 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done))
def c31311 : Cut := ⟨31311,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31311 : AnnotatedLeaf := [⟨⟨13383166868671808,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11335019469848283,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30441363050825527,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16898044648582316,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31311 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)
def c31312 : Cut := ⟨31312,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31312 : AnnotatedLeaf := [⟨⟨3846207676553749,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14363902789157354,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23637669169093683,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30209814403123148,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31312 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c31322 : Cut := ⟨31322,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31322 : AnnotatedLeaf := [⟨⟨5802024803634740,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20488224868536099,[0, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1387253378266194,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨44380090987490901,[0, 9, 2, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t31322 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))
def c31325 : Cut := ⟨31325,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31325 : AnnotatedLeaf := [⟨⟨188119031372561,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨42069490619481138,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1721484528430931,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28078499858643304,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31325 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c31333 : Cut := ⟨31333,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31333 : AnnotatedLeaf := [⟨⟨30355732790787942,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27660807017651374,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4741365625200615,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9299688604288004,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31333 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))
def c31434 : Cut := ⟨31434,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(225491328345906533,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-1359848396685640),(538180155470774,1076360310941548)]⟩
def f31434 : AnnotatedLeaf := [⟨⟨7162619235655607,[11, 6, 2, 7, 1, 5, 10]⟩,(.rotate 5 .terminal)⟩,⟨⟨6253463240326267,[11, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26142577957050820,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32498933604895240,[2, 12, 1, 8, 5, 10, 0, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t31434 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c31285,c31290,c31311,c31312,c31322,c31325,c31333,c31434]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31285,t31285,c31285.box),(f31290,t31290,c31290.box),(f31311,t31311,c31311.box),(f31312,t31312,c31312.box),(f31322,t31322,c31322.box),(f31325,t31325,c31325.box),(f31333,t31333,c31333.box),(f31434,t31434,c31434.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31285 : FifthStrict.CornerKernel.rawCheck f31285 t31285 c31285.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31285 : StrictCut c31285 := physical c31285 f31285 t31285 check31285
theorem check31290 : FifthStrict.CornerKernel.rawCheck f31290 t31290 c31290.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31290 : StrictCut c31290 := physical c31290 f31290 t31290 check31290
theorem check31311 : FifthStrict.CornerKernel.rawCheck f31311 t31311 c31311.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31311 : StrictCut c31311 := physical c31311 f31311 t31311 check31311
theorem check31312 : FifthStrict.CornerKernel.rawCheck f31312 t31312 c31312.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31312 : StrictCut c31312 := physical c31312 f31312 t31312 check31312
theorem check31322 : FifthStrict.CornerKernel.rawCheck f31322 t31322 c31322.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31322 : StrictCut c31322 := physical c31322 f31322 t31322 check31322
theorem check31325 : FifthStrict.CornerKernel.rawCheck f31325 t31325 c31325.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31325 : StrictCut c31325 := physical c31325 f31325 t31325 check31325
theorem check31333 : FifthStrict.CornerKernel.rawCheck f31333 t31333 c31333.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31333 : StrictCut c31333 := physical c31333 f31333 t31333 check31333
theorem check31434 : FifthStrict.CornerKernel.rawCheck f31434 t31434 c31434.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31434 : StrictCut c31434 := physical c31434 f31434 t31434 check31434
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31285
  · exact area31290
  · exact area31311
  · exact area31312
  · exact area31322
  · exact area31325
  · exact area31333
  · exact area31434
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0724
