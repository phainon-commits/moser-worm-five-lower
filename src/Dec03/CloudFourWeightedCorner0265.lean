import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0265
def c9141 : Cut := ⟨9141,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9141 : AnnotatedLeaf := [⟨⟨13774149658313497,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1983750826052271,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨56299693553562166,[0, 9, 8, 5, 1, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t9141 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c9322 : Cut := ⟨9322,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9322 : AnnotatedLeaf := [⟨⟨28772081683973771,[4, 0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨37542544513300086,[6, 2, 7, 1, 8, 5, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5742967840654078,[6, 2, 7, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t9322 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c9416 : Cut := ⟨9416,[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(8899019909387791,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9416 : AnnotatedLeaf := [⟨⟨31127145261347652,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13796975616833118,[9, 2, 6, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27133473159747164,[8, 9, 2, 10, 1, 7]⟩,(.cut 0 2 true (.side 9 true) .terminal .terminal)⟩]
def t9416 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c9424 : Cut := ⟨9424,[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)]⟩
def f9424 : AnnotatedLeaf := [⟨⟨6958500255035107,[4, 12, 0, 2, 6, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨35792410712628258,[2, 6, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29306683070264570,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t9424 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c9566 : Cut := ⟨9566,[(16506554754733027,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f9566 : AnnotatedLeaf := [⟨⟨25364191315981400,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨20094377134298980,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26599025587647554,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t9566 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c9747 : Cut := ⟨9747,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9747 : AnnotatedLeaf := [⟨⟨31886140725600886,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5944344670953116,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨34227108641373932,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9747 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c9870 : Cut := ⟨9870,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4236915192412066,-2152720621883098)]⟩
def f9870 : AnnotatedLeaf := [⟨⟨15382334414984743,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1584349631547123,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨55090909991396068,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9870 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c9962 : Cut := ⟨9962,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]⟩
def f9962 : AnnotatedLeaf := [⟨⟨12817119591628369,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33176818119436960,[0, 6, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26063656326862605,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9962 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done .done) .done)
def cuts : List Cut := [c9141,c9322,c9416,c9424,c9566,c9747,c9870,c9962]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9141,t9141,c9141.box),(f9322,t9322,c9322.box),(f9416,t9416,c9416.box),(f9424,t9424,c9424.box),(f9566,t9566,c9566.box),(f9747,t9747,c9747.box),(f9870,t9870,c9870.box),(f9962,t9962,c9962.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9141 : FifthStrict.CornerKernel.rawCheck f9141 t9141 c9141.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9141 : StrictCut c9141 := physical c9141 f9141 t9141 check9141
theorem check9322 : FifthStrict.CornerKernel.rawCheck f9322 t9322 c9322.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9322 : StrictCut c9322 := physical c9322 f9322 t9322 check9322
theorem check9416 : FifthStrict.CornerKernel.rawCheck f9416 t9416 c9416.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9416 : StrictCut c9416 := physical c9416 f9416 t9416 check9416
theorem check9424 : FifthStrict.CornerKernel.rawCheck f9424 t9424 c9424.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9424 : StrictCut c9424 := physical c9424 f9424 t9424 check9424
theorem check9566 : FifthStrict.CornerKernel.rawCheck f9566 t9566 c9566.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9566 : StrictCut c9566 := physical c9566 f9566 t9566 check9566
theorem check9747 : FifthStrict.CornerKernel.rawCheck f9747 t9747 c9747.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9747 : StrictCut c9747 := physical c9747 f9747 t9747 check9747
theorem check9870 : FifthStrict.CornerKernel.rawCheck f9870 t9870 c9870.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9870 : StrictCut c9870 := physical c9870 f9870 t9870 check9870
theorem check9962 : FifthStrict.CornerKernel.rawCheck f9962 t9962 c9962.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9962 : StrictCut c9962 := physical c9962 f9962 t9962 check9962
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9141
  · exact area9322
  · exact area9416
  · exact area9424
  · exact area9566
  · exact area9747
  · exact area9870
  · exact area9962
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0265
