import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0101
def c12527 : Cut := ⟨12527,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(1768559438007110,7074237752028440),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12527 : AnnotatedLeaf := [⟨⟨12877063655590175,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35898903333820219,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22332601441382671,[0, 9, 6, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨949025607134869,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12527 : CornerProof.Search := (.branch (2,3) .done .done)
def c12534 : Cut := ⟨12534,[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,10611356628042660),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-1359848396685640),(0,4305441243766194)]⟩
def f12534 : AnnotatedLeaf := [⟨⟨5799006016988090,[0, 2, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28527327588700731,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10971194768828074,[9, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26760065663411039,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t12534 : CornerProof.Search := (.branch (1,3) .done .done)
def c12576 : Cut := ⟨12576,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f12576 : AnnotatedLeaf := [⟨⟨3693294331996751,[4, 7, 0, 2, 5, 1, 11]⟩,.terminal⟩,⟨⟨10282370080795255,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨24160830744687933,[4, 7, 12, 9, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33921098880447995,[4, 7, 12, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t12576 : CornerProof.Search := (.branch (0,3) .done .done)
def c12584 : Cut := ⟨12584,[(0,1179039625338073),(120262041784483484,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12584 : AnnotatedLeaf := [⟨⟨32606509860685277,[2, 5, 12, 1, 9, 4, 7, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5815167022121323,[0, 12, 1, 9, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18271111038116694,[4, 11, 2, 12, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨15364806117004641,[2, 3, 12, 1, 9, 4, 7, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩]
def t12584 : CornerProof.Search := (.branch (1,0) .done .done)
def c12760 : Cut := ⟨12760,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12760 : AnnotatedLeaf := [⟨⟨17847345227496034,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9666465927981822,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20602226086711370,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23941556795738708,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t12760 : CornerProof.Search := (.branch (1,0) .done .done)
def c12939 : Cut := ⟨12939,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f12939 : AnnotatedLeaf := [⟨⟨9470151065863387,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14179950704332817,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨15421069983466148,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32986422284265582,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12939 : CornerProof.Search := (.branch (1,3) .done .done)
def c13022 : Cut := ⟨13022,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8455701414740128,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f13022 : AnnotatedLeaf := [⟨⟨22270183063756791,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨10494180125595643,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2439797211839073,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36853433636736428,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t13022 : CornerProof.Search := (.branch (2,3) .done .done)
def c13040 : Cut := ⟨13040,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f13040 : AnnotatedLeaf := [⟨⟨15810868220356167,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨7108118993078916,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29744123064077148,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19394483760415703,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t13040 : CornerProof.Search := (.branch (2,1) .done .done)
def cuts : List Cut := [c12527,c12534,c12576,c12584,c12760,c12939,c13022,c13040]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12527,t12527,c12527.box),(f12534,t12534,c12534.box),(f12576,t12576,c12576.box),(f12584,t12584,c12584.box),(f12760,t12760,c12760.box),(f12939,t12939,c12939.box),(f13022,t13022,c13022.box),(f13040,t13040,c13040.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12527 : FifthStrict.CornerKernel.rawCheck f12527 t12527 c12527.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12527 : StrictCut c12527 := physical c12527 f12527 t12527 check12527
theorem check12534 : FifthStrict.CornerKernel.rawCheck f12534 t12534 c12534.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12534 : StrictCut c12534 := physical c12534 f12534 t12534 check12534
theorem check12576 : FifthStrict.CornerKernel.rawCheck f12576 t12576 c12576.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12576 : StrictCut c12576 := physical c12576 f12576 t12576 check12576
theorem check12584 : FifthStrict.CornerKernel.rawCheck f12584 t12584 c12584.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12584 : StrictCut c12584 := physical c12584 f12584 t12584 check12584
theorem check12760 : FifthStrict.CornerKernel.rawCheck f12760 t12760 c12760.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12760 : StrictCut c12760 := physical c12760 f12760 t12760 check12760
theorem check12939 : FifthStrict.CornerKernel.rawCheck f12939 t12939 c12939.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12939 : StrictCut c12939 := physical c12939 f12939 t12939 check12939
theorem check13022 : FifthStrict.CornerKernel.rawCheck f13022 t13022 c13022.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13022 : StrictCut c13022 := physical c13022 f13022 t13022 check13022
theorem check13040 : FifthStrict.CornerKernel.rawCheck f13040 t13040 c13040.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13040 : StrictCut c13040 := physical c13040 f13040 t13040 check13040
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12527
  · exact area12534
  · exact area12576
  · exact area12584
  · exact area12760
  · exact area12939
  · exact area13022
  · exact area13040
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0101
