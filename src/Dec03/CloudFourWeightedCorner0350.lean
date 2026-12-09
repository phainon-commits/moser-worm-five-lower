import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0350
def c28496 : Cut := ⟨28496,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28496 : AnnotatedLeaf := [⟨⟨9982714540463610,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29766607483397663,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨22404242420816114,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9904029593250547,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩]
def t28496 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c28498 : Cut := ⟨28498,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28498 : AnnotatedLeaf := [⟨⟨30835720541216519,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11317213954986703,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7792572446666291,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨22112087095058421,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28498 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c28617 : Cut := ⟨28617,[(70742377520284405,71921417145622478),(341331971535372243,342216251254375798),(0,7074237752028440),(-4079545190056918,-2719696793371279),(-7534522176590841,-5381801554707744),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28617 : AnnotatedLeaf := [⟨⟨3419813997536121,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28679579304122568,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26833230782669329,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13124969953599916,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t28617 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done .done))
def c28647 : Cut := ⟨28647,[(0,2358079250676146),(436834181187756186,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15564196036948646),(-5439393586742557,0),(0,8388888172396281)]⟩
def f28647 : AnnotatedLeaf := [⟨⟨679520190106967,[8, 0, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31475263167725113,[8, 0, 2, 6, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32938683152347821,[2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6964127527748032,[8, 9, 10, 1, 11, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28647 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c28703 : Cut := ⟨28703,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f28703 : AnnotatedLeaf := [⟨⟨14520600314016142,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7754985123738453,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11760395119177344,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38021613480995994,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t28703 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c28723 : Cut := ⟨28723,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-12916323731298583,-10763603109415486),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28723 : AnnotatedLeaf := [⟨⟨14521446140576406,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3438009552275023,[2, 7, 10, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28847777105722399,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25250361239354106,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28723 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done .done))
def c28773 : Cut := ⟨28773,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f28773 : AnnotatedLeaf := [⟨⟨881669338762351,[0, 9, 6, 2, 1, 3, 8, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18156809607516436,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20231151094694252,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32787963996954894,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t28773 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c28775 : Cut := ⟨28775,[(63668139768255964,66026219018932111),(339563412097365133,340447691816368688),(0,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28775 : AnnotatedLeaf := [⟨⟨12002153403208329,[2, 10, 1, 8, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨37914695325568340,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3599440900935565,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18541304408215700,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28775 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def cuts : List Cut := [c28496,c28498,c28617,c28647,c28703,c28723,c28773,c28775]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28496,t28496,c28496.box),(f28498,t28498,c28498.box),(f28617,t28617,c28617.box),(f28647,t28647,c28647.box),(f28703,t28703,c28703.box),(f28723,t28723,c28723.box),(f28773,t28773,c28773.box),(f28775,t28775,c28775.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28496 : FifthStrict.CornerKernel.rawCheck f28496 t28496 c28496.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28496 : StrictCut c28496 := physical c28496 f28496 t28496 check28496
theorem check28498 : FifthStrict.CornerKernel.rawCheck f28498 t28498 c28498.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28498 : StrictCut c28498 := physical c28498 f28498 t28498 check28498
theorem check28617 : FifthStrict.CornerKernel.rawCheck f28617 t28617 c28617.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28617 : StrictCut c28617 := physical c28617 f28617 t28617 check28617
theorem check28647 : FifthStrict.CornerKernel.rawCheck f28647 t28647 c28647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28647 : StrictCut c28647 := physical c28647 f28647 t28647 check28647
theorem check28703 : FifthStrict.CornerKernel.rawCheck f28703 t28703 c28703.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28703 : StrictCut c28703 := physical c28703 f28703 t28703 check28703
theorem check28723 : FifthStrict.CornerKernel.rawCheck f28723 t28723 c28723.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28723 : StrictCut c28723 := physical c28723 f28723 t28723 check28723
theorem check28773 : FifthStrict.CornerKernel.rawCheck f28773 t28773 c28773.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28773 : StrictCut c28773 := physical c28773 f28773 t28773 check28773
theorem check28775 : FifthStrict.CornerKernel.rawCheck f28775 t28775 c28775.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28775 : StrictCut c28775 := physical c28775 f28775 t28775 check28775
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28496
  · exact area28498
  · exact area28617
  · exact area28647
  · exact area28703
  · exact area28723
  · exact area28773
  · exact area28775
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0350
