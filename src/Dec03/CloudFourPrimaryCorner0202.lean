import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0202
def c967 : Cut := ⟨967,[(58362461454234633,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f967 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t967 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,3) (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done) .done))
def c970 : Cut := ⟨970,[(58951981266903670,61310060517579817),(330720614907329582,332489174345336692),(2652839157010665,3537118876014220),(-6799241983428197,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f970 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t970 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done))) .done)
def c975 : Cut := ⟨975,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-4305441243766195,-2707502126444269),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f975 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t975 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)) .done) .done)
def c986 : Cut := ⟨986,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,3229080932824645)]⟩
def f986 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩]
def t986 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done))
def c1118 : Cut := ⟨1118,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1930404209301639),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f1118 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t1118 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done) .done)
def c1155 : Cut := ⟨1155,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4445750349724966),(-4186195293120649,0),(-2455633453395978,0)]⟩
def f1155 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t1155 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (1,0) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done) .done)
def c1177 : Cut := ⟨1177,[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(8159090380113834,10878787173485113),(-4939894668327283,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f1177 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t1177 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))) .done)
def c1200 : Cut := ⟨1200,[(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(13598483966856391,16162702810147974),(-6458161865649292,-5919981710178518),(2872248844845064,5439393586742556),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,-182238699353502)]⟩
def f1200 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t1200 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done)) .done)
def cuts : List Cut := [c967,c970,c975,c986,c1118,c1155,c1177,c1200]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f967,t967,c967.box),(f970,t970,c970.box),(f975,t975,c975.box),(f986,t986,c986.box),(f1118,t1118,c1118.box),(f1155,t1155,c1155.box),(f1177,t1177,c1177.box),(f1200,t1200,c1200.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check967 : FifthStrict.CornerKernel.rawCheck f967 t967 c967.box = true := check_of_batch batchCheckOK 0 rfl
theorem area967 : StrictCut c967 := physical c967 f967 t967 check967
theorem check970 : FifthStrict.CornerKernel.rawCheck f970 t970 c970.box = true := check_of_batch batchCheckOK 1 rfl
theorem area970 : StrictCut c970 := physical c970 f970 t970 check970
theorem check975 : FifthStrict.CornerKernel.rawCheck f975 t975 c975.box = true := check_of_batch batchCheckOK 2 rfl
theorem area975 : StrictCut c975 := physical c975 f975 t975 check975
theorem check986 : FifthStrict.CornerKernel.rawCheck f986 t986 c986.box = true := check_of_batch batchCheckOK 3 rfl
theorem area986 : StrictCut c986 := physical c986 f986 t986 check986
theorem check1118 : FifthStrict.CornerKernel.rawCheck f1118 t1118 c1118.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1118 : StrictCut c1118 := physical c1118 f1118 t1118 check1118
theorem check1155 : FifthStrict.CornerKernel.rawCheck f1155 t1155 c1155.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1155 : StrictCut c1155 := physical c1155 f1155 t1155 check1155
theorem check1177 : FifthStrict.CornerKernel.rawCheck f1177 t1177 c1177.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1177 : StrictCut c1177 := physical c1177 f1177 t1177 check1177
theorem check1200 : FifthStrict.CornerKernel.rawCheck f1200 t1200 c1200.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1200 : StrictCut c1200 := physical c1200 f1200 t1200 check1200
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area967
  · exact area970
  · exact area975
  · exact area986
  · exact area1118
  · exact area1155
  · exact area1177
  · exact area1200
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0202
