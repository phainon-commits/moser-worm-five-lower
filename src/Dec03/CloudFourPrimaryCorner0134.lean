import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0134
def c878 : Cut := ⟨878,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-807270233206162,-538180155470775)]⟩
def f878 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t878 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))
def c924 : Cut := ⟨924,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1883630544147711),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-672725194338469,-538180155470775)]⟩
def f924 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t924 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)
def c929 : Cut := ⟨929,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-5439393586742557,-5099431487571148),(-3767261088295421,-3229080932824647),(-8329071429699541,-8159090380113836),(-5381801554707744,-4843621399236970),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f929 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t929 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,0) .done .done) .done)))
def c969 : Cut := ⟨969,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(0,3537118876014220),(-2719696793371279,-2379734694199870),(-1614540466412324,-1345450388676937),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]⟩
def f969 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t969 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done)
def c987 : Cut := ⟨987,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2985687673987094),(-1359848396685640,0),(0,1076360310941548)]⟩
def f987 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t987 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done))
def c990 : Cut := ⟨990,[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(0,538180155470774),(-16318180760227671,-10959185434032931),(-4135982679291259,-1171982179381759),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f990 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t990 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)
def c1011 : Cut := ⟨1011,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-14278408165199213,-13938446066027803),(1076360310941548,1614540466412322),(-20985557210783211,-16318180760227671),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-4127559146548225,0)]⟩
def f1011 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t1011 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c1038 : Cut := ⟨1038,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10092112802094843),(-13598483966856393,-10878787173485114),(11038494904334836,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f1038 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1038 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c878,c924,c929,c969,c987,c990,c1011,c1038]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f878,t878,c878.box),(f924,t924,c924.box),(f929,t929,c929.box),(f969,t969,c969.box),(f987,t987,c987.box),(f990,t990,c990.box),(f1011,t1011,c1011.box),(f1038,t1038,c1038.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check878 : FifthStrict.CornerKernel.rawCheck f878 t878 c878.box = true := check_of_batch batchCheckOK 0 rfl
theorem area878 : StrictCut c878 := physical c878 f878 t878 check878
theorem check924 : FifthStrict.CornerKernel.rawCheck f924 t924 c924.box = true := check_of_batch batchCheckOK 1 rfl
theorem area924 : StrictCut c924 := physical c924 f924 t924 check924
theorem check929 : FifthStrict.CornerKernel.rawCheck f929 t929 c929.box = true := check_of_batch batchCheckOK 2 rfl
theorem area929 : StrictCut c929 := physical c929 f929 t929 check929
theorem check969 : FifthStrict.CornerKernel.rawCheck f969 t969 c969.box = true := check_of_batch batchCheckOK 3 rfl
theorem area969 : StrictCut c969 := physical c969 f969 t969 check969
theorem check987 : FifthStrict.CornerKernel.rawCheck f987 t987 c987.box = true := check_of_batch batchCheckOK 4 rfl
theorem area987 : StrictCut c987 := physical c987 f987 t987 check987
theorem check990 : FifthStrict.CornerKernel.rawCheck f990 t990 c990.box = true := check_of_batch batchCheckOK 5 rfl
theorem area990 : StrictCut c990 := physical c990 f990 t990 check990
theorem check1011 : FifthStrict.CornerKernel.rawCheck f1011 t1011 c1011.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1011 : StrictCut c1011 := physical c1011 f1011 t1011 check1011
theorem check1038 : FifthStrict.CornerKernel.rawCheck f1038 t1038 c1038.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1038 : StrictCut c1038 := physical c1038 f1038 t1038 check1038
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area878
  · exact area924
  · exact area929
  · exact area969
  · exact area987
  · exact area990
  · exact area1011
  · exact area1038
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0134
