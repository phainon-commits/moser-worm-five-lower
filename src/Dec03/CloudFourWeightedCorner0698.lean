import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0698
def c7691 : Cut := ⟨7691,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7691 : AnnotatedLeaf := [⟨⟨20522154463237326,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37881509811237824,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3779148429583856,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9874781333868928,[9, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩]
def t7691 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
def c8086 : Cut := ⟨8086,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8476337448664696,-8341792409797002),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8086 : AnnotatedLeaf := [⟨⟨30584424366004154,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7078615573474105,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19901741585087974,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14492812513361702,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t8086 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))))
def c8150 : Cut := ⟨8150,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-10878787173485114,-8159090380113836),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8150 : AnnotatedLeaf := [⟨⟨560449627526239,[0, 6, 2, 10, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29800544592610831,[0, 6, 2, 10, 1, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨9890288137996179,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31806311679794685,[0, 6, 2, 10, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t8150 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done))
def c8321 : Cut := ⟨8321,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]⟩
def f8321 : AnnotatedLeaf := [⟨⟨1709494000667832,[0, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25470948100313104,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26909859782530618,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17967292154416381,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8321 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done)
def c8556 : Cut := ⟨8556,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f8556 : AnnotatedLeaf := [⟨⟨9233046921775872,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11611615643039413,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28851483935684715,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22361447537427934,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t8556 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done)
def c8671 : Cut := ⟨8671,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f8671 : AnnotatedLeaf := [⟨⟨1655399356017243,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23541922136612628,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23701687585595175,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23158584959702888,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t8671 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)
def c9118 : Cut := ⟨9118,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f9118 : AnnotatedLeaf := [⟨⟨24306425563545358,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15062616038222578,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7968327059181190,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24720225376978808,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t9118 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c9119 : Cut := ⟨9119,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-1614540466412324,-1076360310941549)]⟩
def f9119 : AnnotatedLeaf := [⟨⟨24306425563545358,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15062616038222578,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7968327059181190,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24720225376978808,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t9119 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c7691,c8086,c8150,c8321,c8556,c8671,c9118,c9119]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7691,t7691,c7691.box),(f8086,t8086,c8086.box),(f8150,t8150,c8150.box),(f8321,t8321,c8321.box),(f8556,t8556,c8556.box),(f8671,t8671,c8671.box),(f9118,t9118,c9118.box),(f9119,t9119,c9119.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7691 : FifthStrict.CornerKernel.rawCheck f7691 t7691 c7691.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7691 : StrictCut c7691 := physical c7691 f7691 t7691 check7691
theorem check8086 : FifthStrict.CornerKernel.rawCheck f8086 t8086 c8086.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8086 : StrictCut c8086 := physical c8086 f8086 t8086 check8086
theorem check8150 : FifthStrict.CornerKernel.rawCheck f8150 t8150 c8150.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8150 : StrictCut c8150 := physical c8150 f8150 t8150 check8150
theorem check8321 : FifthStrict.CornerKernel.rawCheck f8321 t8321 c8321.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8321 : StrictCut c8321 := physical c8321 f8321 t8321 check8321
theorem check8556 : FifthStrict.CornerKernel.rawCheck f8556 t8556 c8556.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8556 : StrictCut c8556 := physical c8556 f8556 t8556 check8556
theorem check8671 : FifthStrict.CornerKernel.rawCheck f8671 t8671 c8671.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8671 : StrictCut c8671 := physical c8671 f8671 t8671 check8671
theorem check9118 : FifthStrict.CornerKernel.rawCheck f9118 t9118 c9118.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9118 : StrictCut c9118 := physical c9118 f9118 t9118 check9118
theorem check9119 : FifthStrict.CornerKernel.rawCheck f9119 t9119 c9119.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9119 : StrictCut c9119 := physical c9119 f9119 t9119 check9119
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7691
  · exact area8086
  · exact area8150
  · exact area8321
  · exact area8556
  · exact area8671
  · exact area9118
  · exact area9119
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0698
