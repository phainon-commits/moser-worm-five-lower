import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0458
def c20787 : Cut := ⟨20787,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f20787 : AnnotatedLeaf := [⟨⟨33668447555949758,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨38389146481978177,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t20787 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done .done) .done))
def c20818 : Cut := ⟨20818,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(0,1359848396685639),(-4305441243766195,0)]⟩
def f20818 : AnnotatedLeaf := [⟨⟨56482253645542978,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15575340392384957,[4, 2, 10, 1]⟩,.terminal⟩]
def t20818 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))
def c20867 : Cut := ⟨20867,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20867 : AnnotatedLeaf := [⟨⟨32374024896605969,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39683569141321966,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩]
def t20867 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done)
def c20929 : Cut := ⟨20929,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f20929 : AnnotatedLeaf := [⟨⟨34659012204319671,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨37398581833608264,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20929 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)
def c21004 : Cut := ⟨21004,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12812996744327896,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f21004 : AnnotatedLeaf := [⟨⟨31567661003817616,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨40489933034110319,[5, 10, 1, 7, 4, 0]⟩,(.rotate 5 .terminal)⟩]
def t21004 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))
def c21036 : Cut := ⟨21036,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f21036 : AnnotatedLeaf := [⟨⟨36600819744050595,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨35456774293877340,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t21036 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c21179 : Cut := ⟨21179,[(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-1359848396685640),(2152720621883097,6458161865649291)]⟩
def f21179 : AnnotatedLeaf := [⟨⟨27969640289602385,[7, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44087953748325550,[7, 2, 5, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t21179 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c21456 : Cut := ⟨21456,[(0,4716158501352293),(113187804032455044,141484755040568805),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(10763603109415485,12811288979349197),(10878787173485113,21757574346970226),(8610882487532388,17178798472891842),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f21456 : AnnotatedLeaf := [⟨⟨1339275341098261,[0, 9, 1, 3, 11, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨70718318696829674,[0, 9, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t21456 : CornerProof.Search := (.branch (0,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c20787,c20818,c20867,c20929,c21004,c21036,c21179,c21456]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20787,t20787,c20787.box),(f20818,t20818,c20818.box),(f20867,t20867,c20867.box),(f20929,t20929,c20929.box),(f21004,t21004,c21004.box),(f21036,t21036,c21036.box),(f21179,t21179,c21179.box),(f21456,t21456,c21456.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20787 : FifthStrict.CornerKernel.rawCheck f20787 t20787 c20787.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20787 : StrictCut c20787 := physical c20787 f20787 t20787 check20787
theorem check20818 : FifthStrict.CornerKernel.rawCheck f20818 t20818 c20818.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20818 : StrictCut c20818 := physical c20818 f20818 t20818 check20818
theorem check20867 : FifthStrict.CornerKernel.rawCheck f20867 t20867 c20867.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20867 : StrictCut c20867 := physical c20867 f20867 t20867 check20867
theorem check20929 : FifthStrict.CornerKernel.rawCheck f20929 t20929 c20929.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20929 : StrictCut c20929 := physical c20929 f20929 t20929 check20929
theorem check21004 : FifthStrict.CornerKernel.rawCheck f21004 t21004 c21004.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21004 : StrictCut c21004 := physical c21004 f21004 t21004 check21004
theorem check21036 : FifthStrict.CornerKernel.rawCheck f21036 t21036 c21036.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21036 : StrictCut c21036 := physical c21036 f21036 t21036 check21036
theorem check21179 : FifthStrict.CornerKernel.rawCheck f21179 t21179 c21179.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21179 : StrictCut c21179 := physical c21179 f21179 t21179 check21179
theorem check21456 : FifthStrict.CornerKernel.rawCheck f21456 t21456 c21456.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21456 : StrictCut c21456 := physical c21456 f21456 t21456 check21456
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20787
  · exact area20818
  · exact area20867
  · exact area20929
  · exact area21004
  · exact area21036
  · exact area21179
  · exact area21456
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0458
