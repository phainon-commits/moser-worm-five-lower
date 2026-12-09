import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0174
def c28304 : Cut := ⟨28304,[(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f28304 : AnnotatedLeaf := [⟨⟨14702941983671525,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1586749581774150,[0, 6, 2, 7, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12334112638875744,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20829000054117607,[0, 2, 7, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22604789779488907,[0, 9, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t28304 : CornerProof.Search := (.branch (1,0) .done .done)
def c28311 : Cut := ⟨28311,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5381801554707744),(9518938776799473,10198862975142293),(-11839963420357035,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f28311 : AnnotatedLeaf := [⟨⟨20161518547087595,[0, 9, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4334581987648060,[0, 6, 7, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6495513646590305,[0, 2, 10, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29775904210074545,[0, 9, 6, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11290075646527428,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28311 : CornerProof.Search := (.branch (1,3) .done .done)
def c28381 : Cut := ⟨28381,[(70742377520284405,75458536021636699),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f28381 : AnnotatedLeaf := [⟨⟨4446363843634241,[4, 0, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1658775396754332,[4, 9, 2, 10, 1, 3]⟩,(.rotate 5 .terminal)⟩,⟨⟨19742578609808341,[4, 0, 9, 2, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12781843135166912,[4, 6, 7, 10, 1, 11, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33428033052564107,[4, 0, 9, 2, 1, 11, 3]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t28381 : CornerProof.Search := (.branch (1,3) .done .done)
def c28382 : Cut := ⟨28382,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]⟩
def f28382 : AnnotatedLeaf := [⟨⟨22241829098836977,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28034491447683683,[4, 9, 6, 2, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3868142724886692,[9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1303673267847516,[9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16609457498673065,[9, 2, 7, 1, 5]⟩,.terminal⟩]
def t28382 : CornerProof.Search := (.branch (1,0) .done .done)
def c28420 : Cut := ⟨28420,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f28420 : AnnotatedLeaf := [⟨⟨11723686963161791,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1599326298064748,[4, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18515331950479365,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31365263111668093,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8853985714553937,[6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28420 : CornerProof.Search := (.branch (0,3) .done .done)
def c28501 : Cut := ⟨28501,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f28501 : AnnotatedLeaf := [⟨⟨4518465253135708,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30493501043567610,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5484142577619208,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13899502980682766,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨17661982182922641,[2, 7, 1, 11, 3, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t28501 : CornerProof.Search := (.branch (0,0) .done .done)
def c28564 : Cut := ⟨28564,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2690900777353873,-1076360310941549)]⟩
def f28564 : AnnotatedLeaf := [⟨⟨8368123399211841,[4, 0, 6, 2, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨140831018971558,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨22988072674042263,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15387946533250847,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25172620412451425,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28564 : CornerProof.Search := (.branch (2,3) .done .done)
def c28722 : Cut := ⟨28722,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28722 : AnnotatedLeaf := [⟨⟨13385271022475309,[0, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9189388018181826,[0, 2, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17341541269602441,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17482243233563908,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14659150494104449,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28722 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c28304,c28311,c28381,c28382,c28420,c28501,c28564,c28722]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28304,t28304,c28304.box),(f28311,t28311,c28311.box),(f28381,t28381,c28381.box),(f28382,t28382,c28382.box),(f28420,t28420,c28420.box),(f28501,t28501,c28501.box),(f28564,t28564,c28564.box),(f28722,t28722,c28722.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28304 : FifthStrict.CornerKernel.rawCheck f28304 t28304 c28304.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28304 : StrictCut c28304 := physical c28304 f28304 t28304 check28304
theorem check28311 : FifthStrict.CornerKernel.rawCheck f28311 t28311 c28311.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28311 : StrictCut c28311 := physical c28311 f28311 t28311 check28311
theorem check28381 : FifthStrict.CornerKernel.rawCheck f28381 t28381 c28381.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28381 : StrictCut c28381 := physical c28381 f28381 t28381 check28381
theorem check28382 : FifthStrict.CornerKernel.rawCheck f28382 t28382 c28382.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28382 : StrictCut c28382 := physical c28382 f28382 t28382 check28382
theorem check28420 : FifthStrict.CornerKernel.rawCheck f28420 t28420 c28420.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28420 : StrictCut c28420 := physical c28420 f28420 t28420 check28420
theorem check28501 : FifthStrict.CornerKernel.rawCheck f28501 t28501 c28501.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28501 : StrictCut c28501 := physical c28501 f28501 t28501 check28501
theorem check28564 : FifthStrict.CornerKernel.rawCheck f28564 t28564 c28564.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28564 : StrictCut c28564 := physical c28564 f28564 t28564 check28564
theorem check28722 : FifthStrict.CornerKernel.rawCheck f28722 t28722 c28722.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28722 : StrictCut c28722 := physical c28722 f28722 t28722 check28722
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28304
  · exact area28311
  · exact area28381
  · exact area28382
  · exact area28420
  · exact area28501
  · exact area28564
  · exact area28722
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0174
