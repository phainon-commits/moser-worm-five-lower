import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0032
def c34561 : Cut := ⟨34561,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3426583911138775,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f34561 : AnnotatedLeaf := [⟨⟨36049645370589367,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36007948667338568,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t34561 : CornerProof.Search := (.branch (1,0) .done .done)
def c34668 : Cut := ⟨34668,[(60720540704910780,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f34668 : AnnotatedLeaf := [⟨⟨34837498072118084,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨37220095965809851,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34668 : CornerProof.Search := (.branch (0,1) .done .done)
def c34770 : Cut := ⟨34770,[(66026219018932111,68384298269608258),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-11436328303753955,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f34770 : AnnotatedLeaf := [⟨⟨39130500517828669,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32927093520099266,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34770 : CornerProof.Search := (.branch (0,3) .done .done)
def c34823 : Cut := ⟨34823,[(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34823 : AnnotatedLeaf := [⟨⟨35662246667391680,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36395347370536255,[9, 6, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t34823 : CornerProof.Search := (.branch (1,1) .done .done)
def c34876 : Cut := ⟨34876,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(-1359848396685640,0),(-5381801554707744,-5112711476972357),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2287265660750792,-2152720621883098)]⟩
def f34876 : AnnotatedLeaf := [⟨⟨7104728027652967,[2, 10, 1, 8, 5, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨64952866010274968,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34876 : CornerProof.Search := (.branch (1,3) .done .done)
def c34880 : Cut := ⟨34880,[(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-4759469388399738,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f34880 : AnnotatedLeaf := [⟨⟨21075415336391516,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨50982178701536419,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t34880 : CornerProof.Search := (.branch (1,1) .done .done)
def c34905 : Cut := ⟨34905,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f34905 : AnnotatedLeaf := [⟨⟨43019279028306493,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29038315009621442,[0, 2, 7, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t34905 : CornerProof.Search := (.branch (1,1) .done .done)
def c34927 : Cut := ⟨34927,[(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(222838489188895868,226375608064910089),(-13598483966856393,-12238635570170754),(-5381801554707744,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f34927 : AnnotatedLeaf := [⟨⟨23005670674703873,[0, 6, 2, 12, 1, 3, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49051923363224062,[0, 6, 2, 1, 9, 3, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34927 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c34561,c34668,c34770,c34823,c34876,c34880,c34905,c34927]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34561,t34561,c34561.box),(f34668,t34668,c34668.box),(f34770,t34770,c34770.box),(f34823,t34823,c34823.box),(f34876,t34876,c34876.box),(f34880,t34880,c34880.box),(f34905,t34905,c34905.box),(f34927,t34927,c34927.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34561 : FifthStrict.CornerKernel.rawCheck f34561 t34561 c34561.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34561 : StrictCut c34561 := physical c34561 f34561 t34561 check34561
theorem check34668 : FifthStrict.CornerKernel.rawCheck f34668 t34668 c34668.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34668 : StrictCut c34668 := physical c34668 f34668 t34668 check34668
theorem check34770 : FifthStrict.CornerKernel.rawCheck f34770 t34770 c34770.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34770 : StrictCut c34770 := physical c34770 f34770 t34770 check34770
theorem check34823 : FifthStrict.CornerKernel.rawCheck f34823 t34823 c34823.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34823 : StrictCut c34823 := physical c34823 f34823 t34823 check34823
theorem check34876 : FifthStrict.CornerKernel.rawCheck f34876 t34876 c34876.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34876 : StrictCut c34876 := physical c34876 f34876 t34876 check34876
theorem check34880 : FifthStrict.CornerKernel.rawCheck f34880 t34880 c34880.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34880 : StrictCut c34880 := physical c34880 f34880 t34880 check34880
theorem check34905 : FifthStrict.CornerKernel.rawCheck f34905 t34905 c34905.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34905 : StrictCut c34905 := physical c34905 f34905 t34905 check34905
theorem check34927 : FifthStrict.CornerKernel.rawCheck f34927 t34927 c34927.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34927 : StrictCut c34927 := physical c34927 f34927 t34927 check34927
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34561
  · exact area34668
  · exact area34770
  · exact area34823
  · exact area34876
  · exact area34880
  · exact area34905
  · exact area34927
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0032
