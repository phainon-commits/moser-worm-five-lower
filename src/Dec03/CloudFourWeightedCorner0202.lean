import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0202
def c17616 : Cut := ⟨17616,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(0,7074237752028440),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17616 : AnnotatedLeaf := [⟨⟨20903243752346702,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨836405641327892,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25682880390758230,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3114905101725701,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3520751774382044,[0, 9, 6, 2, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17999407377387364,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17616 : CornerProof.Search := (.branch (1,0) .done .done)
def c17664 : Cut := ⟨17664,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f17664 : AnnotatedLeaf := [⟨⟨8845057283094536,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨4082126621416655,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9232297099684610,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨22454525290849973,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25930315144120022,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1513272598762136,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t17664 : CornerProof.Search := (.branch (1,1) .done .done)
def c17690 : Cut := ⟨17690,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f17690 : AnnotatedLeaf := [⟨⟨5961060951906005,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3453402924420960,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7144197286556866,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨17071581312591828,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26656302295650858,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨11771049266801416,[0, 9, 6, 2, 7, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t17690 : CornerProof.Search := (.branch (1,1) .done .done)
def c17730 : Cut := ⟨17730,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,8842797190035550),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f17730 : AnnotatedLeaf := [⟨⟨961353508553254,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4440442731463320,[4, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9342023152061538,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨317129290413404,[6, 2, 7, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨17197574087824739,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39799071267611677,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t17730 : CornerProof.Search := (.branch (2,0) .done .done)
def c17963 : Cut := ⟨17963,[(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f17963 : AnnotatedLeaf := [⟨⟨22970072903242371,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1605586660229177,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8835478649438539,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨20224190094713216,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4081287142282700,[0, 9, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14340978588021931,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17963 : CornerProof.Search := (.branch (1,0) .done .done)
def c17964 : Cut := ⟨17964,[(66026219018932111,68384298269608258),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-12570355766772101,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]⟩
def f17964 : AnnotatedLeaf := [⟨⟨9412035833050299,[0, 2, 7, 3, 8, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17089751444651778,[0, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨7577757461167294,[0, 6, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨1311335154436578,[0, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨649863446099120,[0, 9, 6, 2, 7, 3, 8, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36016850698522864,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17964 : CornerProof.Search := (.branch (1,3) .done .done)
def c17985 : Cut := ⟨17985,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f17985 : AnnotatedLeaf := [⟨⟨6988375693811202,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3308996191319627,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24440263945310693,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5307062697595663,[0, 9, 6, 2, 7, 10, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21505960901920016,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10506934607970732,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t17985 : CornerProof.Search := (.branch (1,0) .done .done)
def c18055 : Cut := ⟨18055,[(56593902016227524,61310060517579817),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-11672053373577974,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f18055 : AnnotatedLeaf := [⟨⟨2565664246570388,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1860787638319340,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36135477206073209,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21018314953320822,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1708791295010774,[0, 9, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8768558698633400,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t18055 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c17616,c17664,c17690,c17730,c17963,c17964,c17985,c18055]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17616,t17616,c17616.box),(f17664,t17664,c17664.box),(f17690,t17690,c17690.box),(f17730,t17730,c17730.box),(f17963,t17963,c17963.box),(f17964,t17964,c17964.box),(f17985,t17985,c17985.box),(f18055,t18055,c18055.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17616 : FifthStrict.CornerKernel.rawCheck f17616 t17616 c17616.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17616 : StrictCut c17616 := physical c17616 f17616 t17616 check17616
theorem check17664 : FifthStrict.CornerKernel.rawCheck f17664 t17664 c17664.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17664 : StrictCut c17664 := physical c17664 f17664 t17664 check17664
theorem check17690 : FifthStrict.CornerKernel.rawCheck f17690 t17690 c17690.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17690 : StrictCut c17690 := physical c17690 f17690 t17690 check17690
theorem check17730 : FifthStrict.CornerKernel.rawCheck f17730 t17730 c17730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17730 : StrictCut c17730 := physical c17730 f17730 t17730 check17730
theorem check17963 : FifthStrict.CornerKernel.rawCheck f17963 t17963 c17963.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17963 : StrictCut c17963 := physical c17963 f17963 t17963 check17963
theorem check17964 : FifthStrict.CornerKernel.rawCheck f17964 t17964 c17964.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17964 : StrictCut c17964 := physical c17964 f17964 t17964 check17964
theorem check17985 : FifthStrict.CornerKernel.rawCheck f17985 t17985 c17985.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17985 : StrictCut c17985 := physical c17985 f17985 t17985 check17985
theorem check18055 : FifthStrict.CornerKernel.rawCheck f18055 t18055 c18055.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18055 : StrictCut c18055 := physical c18055 f18055 t18055 check18055
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17616
  · exact area17664
  · exact area17690
  · exact area17730
  · exact area17963
  · exact area17964
  · exact area17985
  · exact area18055
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0202
