import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1035
def c19411 : Cut := ⟨19411,[(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f19411 : AnnotatedLeaf := [⟨⟨1484437453957894,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28225768070861478,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17001290786932492,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12384074492277882,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12962023233898188,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19411 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) (.branch (2,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done))) .done)
def c19973 : Cut := ⟨19973,[(68384298269608258,70742377520284405),(83122293586334172,84890853024341283),(0,14148475504056880),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-13992684042240132,-12916323731298583),(0,8159090380113834),(-8535210484577518,0)]⟩
def f19973 : AnnotatedLeaf := [⟨⟨14704577907228968,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32751782654009352,[0, 9, 8, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19002745513337786,[0, 9, 2, 5, 11, 7, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4300623977431976,[0, 5, 11, 7, 4, 12]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1297863985919852,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t19973 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) .done .done) (.branch (1,0) .done .done))) (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)
def c26989 : Cut := ⟨26989,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f26989 : AnnotatedLeaf := [⟨⟨13865155517370645,[2, 7, 10, 1, 8, 4, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17031208612605090,[9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13596301644159660,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19491706244289501,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8073222019503037,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26989 : CornerProof.Search := (.branch (1,3) (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))) .done)) .done)
def c27361 : Cut := ⟨27361,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f27361 : AnnotatedLeaf := [⟨⟨18437786810367478,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17563371365481737,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3744380856633338,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19495425549571657,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12816629455873723,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27361 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done (.branch (2,2) (.branch (1,1) .done .done) .done)))) .done) .done) .done))
def c27475 : Cut := ⟨27475,[(70742377520284405,75458536021636699),(346637649849393573,360786125353450453),(14148475504056880,17685594380071100),(17678029156913308,19037877553598947),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-1128479568709181),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f27475 : AnnotatedLeaf := [⟨⟨14994831012102918,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1047141460962327,[0, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25842974036398740,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14599308031350237,[0, 9, 2, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨15573339497113712,[0, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t27475 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,1) (.branch (1,2) (.branch (0,0) .done .done) .done) .done) .done))))) .done)
def c28063 : Cut := ⟨28063,[(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,14148475504056880),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28063 : AnnotatedLeaf := [⟨⟨30715929547049461,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22772508346468100,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8346010364775595,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9355189073943395,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨867956705691383,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t28063 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (2,2) (.branch (0,0) (.branch (2,3) (.branch (2,0) .done .done) .done) (.branch (2,0) .done .done)) .done) .done) .done) .done) .done)
def c28655 : Cut := ⟨28655,[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154235164308961),(-10878787173485114,0),(0,8610882487532388)]⟩
def f28655 : AnnotatedLeaf := [⟨⟨29433143643397975,[8, 2, 6, 1, 11]⟩,.terminal⟩,⟨⟨17450743976906169,[2, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨141825269794924,[2, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨12787087211412460,[8, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨12244793936416406,[8, 9, 6, 1, 7]⟩,.terminal⟩]
def t28655 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,2) (.branch (2,0) .done (.branch (2,3) .done .done)) .done)) .done)))))
def c33492 : Cut := ⟨33492,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f33492 : AnnotatedLeaf := [⟨⟨16691805366094631,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6707416433301075,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16353218332983048,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24055842589841059,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8249311315708121,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩]
def t33492 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,2) (.branch (0,3) .done .done) .done)) .done) .done) .done)) .done))
def cuts : List Cut := [c19411,c19973,c26989,c27361,c27475,c28063,c28655,c33492]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19411,t19411,c19411.box),(f19973,t19973,c19973.box),(f26989,t26989,c26989.box),(f27361,t27361,c27361.box),(f27475,t27475,c27475.box),(f28063,t28063,c28063.box),(f28655,t28655,c28655.box),(f33492,t33492,c33492.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19411 : FifthStrict.CornerKernel.rawCheck f19411 t19411 c19411.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19411 : StrictCut c19411 := physical c19411 f19411 t19411 check19411
theorem check19973 : FifthStrict.CornerKernel.rawCheck f19973 t19973 c19973.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19973 : StrictCut c19973 := physical c19973 f19973 t19973 check19973
theorem check26989 : FifthStrict.CornerKernel.rawCheck f26989 t26989 c26989.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26989 : StrictCut c26989 := physical c26989 f26989 t26989 check26989
theorem check27361 : FifthStrict.CornerKernel.rawCheck f27361 t27361 c27361.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27361 : StrictCut c27361 := physical c27361 f27361 t27361 check27361
theorem check27475 : FifthStrict.CornerKernel.rawCheck f27475 t27475 c27475.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27475 : StrictCut c27475 := physical c27475 f27475 t27475 check27475
theorem check28063 : FifthStrict.CornerKernel.rawCheck f28063 t28063 c28063.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28063 : StrictCut c28063 := physical c28063 f28063 t28063 check28063
theorem check28655 : FifthStrict.CornerKernel.rawCheck f28655 t28655 c28655.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28655 : StrictCut c28655 := physical c28655 f28655 t28655 check28655
theorem check33492 : FifthStrict.CornerKernel.rawCheck f33492 t33492 c33492.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33492 : StrictCut c33492 := physical c33492 f33492 t33492 check33492
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19411
  · exact area19973
  · exact area26989
  · exact area27361
  · exact area27475
  · exact area28063
  · exact area28655
  · exact area33492
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1035
