import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0271
def c12868 : Cut := ⟨12868,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12868 : AnnotatedLeaf := [⟨⟨13643174735197060,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34444490910203643,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23969928392527231,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12868 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c13003 : Cut := ⟨13003,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13003 : AnnotatedLeaf := [⟨⟨9828561863670745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3811595171545601,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨58417437002711589,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t13003 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c13076 : Cut := ⟨13076,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13076 : AnnotatedLeaf := [⟨⟨8536857937350007,[0, 6, 2, 10, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15674132002329303,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨47846604098248625,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13076 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c13302 : Cut := ⟨13302,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-7483160244136546,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7038056162308622),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13302 : AnnotatedLeaf := [⟨⟨11317586492747507,[0, 9, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32697637103999735,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28042370441180693,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t13302 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done .done) .done)
def c13392 : Cut := ⟨13392,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12225723750039082),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13392 : AnnotatedLeaf := [⟨⟨23330280575515012,[5, 12, 2, 1, 8]⟩,.terminal⟩,⟨⟨21824663159378338,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨26902650303034585,[5, 0, 2, 7, 10, 1, 8]⟩,.terminal⟩]
def t13392 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c13443 : Cut := ⟨13443,[(66026219018932111,70742377520284405),(332489174345336692,336026293221350912),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f13443 : AnnotatedLeaf := [⟨⟨15841203442828950,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨13061856940767510,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨43154533654331475,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t13443 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c13450 : Cut := ⟨13450,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f13450 : AnnotatedLeaf := [⟨⟨2076494640145263,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨9298286714496307,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨60682812683286365,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13450 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c15236 : Cut := ⟨15236,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15236 : AnnotatedLeaf := [⟨⟨26642148238626770,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨24772196315497686,[0, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20643249483803479,[0, 2, 1, 4]⟩,.terminal⟩]
def t15236 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c12868,c13003,c13076,c13302,c13392,c13443,c13450,c15236]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12868,t12868,c12868.box),(f13003,t13003,c13003.box),(f13076,t13076,c13076.box),(f13302,t13302,c13302.box),(f13392,t13392,c13392.box),(f13443,t13443,c13443.box),(f13450,t13450,c13450.box),(f15236,t15236,c15236.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12868 : FifthStrict.CornerKernel.rawCheck f12868 t12868 c12868.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12868 : StrictCut c12868 := physical c12868 f12868 t12868 check12868
theorem check13003 : FifthStrict.CornerKernel.rawCheck f13003 t13003 c13003.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13003 : StrictCut c13003 := physical c13003 f13003 t13003 check13003
theorem check13076 : FifthStrict.CornerKernel.rawCheck f13076 t13076 c13076.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13076 : StrictCut c13076 := physical c13076 f13076 t13076 check13076
theorem check13302 : FifthStrict.CornerKernel.rawCheck f13302 t13302 c13302.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13302 : StrictCut c13302 := physical c13302 f13302 t13302 check13302
theorem check13392 : FifthStrict.CornerKernel.rawCheck f13392 t13392 c13392.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13392 : StrictCut c13392 := physical c13392 f13392 t13392 check13392
theorem check13443 : FifthStrict.CornerKernel.rawCheck f13443 t13443 c13443.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13443 : StrictCut c13443 := physical c13443 f13443 t13443 check13443
theorem check13450 : FifthStrict.CornerKernel.rawCheck f13450 t13450 c13450.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13450 : StrictCut c13450 := physical c13450 f13450 t13450 check13450
theorem check15236 : FifthStrict.CornerKernel.rawCheck f15236 t15236 c15236.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15236 : StrictCut c15236 := physical c15236 f15236 t15236 check15236
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12868
  · exact area13003
  · exact area13076
  · exact area13302
  · exact area13392
  · exact area13443
  · exact area13450
  · exact area15236
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0271
