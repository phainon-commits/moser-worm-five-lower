import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0213
def c3551 : Cut := ⟨3551,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3551 : AnnotatedLeaf := [⟨⟨6727253542106254,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4813390293803482,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨13031922224655366,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4823975410273636,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27411017953928245,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2812688781427264,[2, 7, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨12437345831733685,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩]
def t3551 : CornerProof.Search := (.branch (2,1) .done .done)
def c4274 : Cut := ⟨4274,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4274 : AnnotatedLeaf := [⟨⟨6982985072184210,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8003792221735055,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11165828538443433,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1639840826067602,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨658612823291143,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5643835902593959,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨37962698653612531,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4274 : CornerProof.Search := (.branch (0,1) .done .done)
def c4292 : Cut := ⟨4292,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4292 : AnnotatedLeaf := [⟨⟨17369658503084011,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17775265079431172,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨150989266374292,[0, 6, 2, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4238093622304961,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9570941265235968,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20582869975800901,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2369776325696627,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4292 : CornerProof.Search := (.branch (0,0) .done .done)
def c4690 : Cut := ⟨4690,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7623028441388459,-7534522176590841),(-14958332363542032,-14361341137461124),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4690 : AnnotatedLeaf := [⟨⟨18988385390583135,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6830882515829929,[6, 2, 10, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨11305037180965267,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12238258901336178,[12, 0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨5907521228694623,[0, 9, 6, 2, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨4726365251719551,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12061143568799251,[6, 2, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t4690 : CornerProof.Search := (.branch (1,0) .done .done)
def c4736 : Cut := ⟨4736,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f4736 : AnnotatedLeaf := [⟨⟨4126190048135314,[0, 9, 2, 3, 11, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨9068927023316685,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨910069109160075,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨195321692104489,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14002082428170821,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15012871120160601,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨28742132616879948,[0, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t4736 : CornerProof.Search := (.branch (1,3) .done .done)
def c5440 : Cut := ⟨5440,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5440 : AnnotatedLeaf := [⟨⟨8917894882824973,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6214923452366403,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19550543248391853,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1111060292757798,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4303793714632317,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22107358603684786,[2, 7, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9852019843269802,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5440 : CornerProof.Search := (.branch (1,3) .done .done)
def c5549 : Cut := ⟨5549,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5549 : AnnotatedLeaf := [⟨⟨333668238294702,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2830903932430166,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29475855048582132,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3960808586436445,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5358645281120192,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16182794877631940,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13914918073432354,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t5549 : CornerProof.Search := (.branch (1,0) .done .done)
def c5713 : Cut := ⟨5713,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5713 : AnnotatedLeaf := [⟨⟨6012513682941301,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4243238250532131,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨775467975140960,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13773649650667968,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24978558985564923,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15493268393536094,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6780897099544555,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5713 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c3551,c4274,c4292,c4690,c4736,c5440,c5549,c5713]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3551,t3551,c3551.box),(f4274,t4274,c4274.box),(f4292,t4292,c4292.box),(f4690,t4690,c4690.box),(f4736,t4736,c4736.box),(f5440,t5440,c5440.box),(f5549,t5549,c5549.box),(f5713,t5713,c5713.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3551 : FifthStrict.CornerKernel.rawCheck f3551 t3551 c3551.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3551 : StrictCut c3551 := physical c3551 f3551 t3551 check3551
theorem check4274 : FifthStrict.CornerKernel.rawCheck f4274 t4274 c4274.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4274 : StrictCut c4274 := physical c4274 f4274 t4274 check4274
theorem check4292 : FifthStrict.CornerKernel.rawCheck f4292 t4292 c4292.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4292 : StrictCut c4292 := physical c4292 f4292 t4292 check4292
theorem check4690 : FifthStrict.CornerKernel.rawCheck f4690 t4690 c4690.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4690 : StrictCut c4690 := physical c4690 f4690 t4690 check4690
theorem check4736 : FifthStrict.CornerKernel.rawCheck f4736 t4736 c4736.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4736 : StrictCut c4736 := physical c4736 f4736 t4736 check4736
theorem check5440 : FifthStrict.CornerKernel.rawCheck f5440 t5440 c5440.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5440 : StrictCut c5440 := physical c5440 f5440 t5440 check5440
theorem check5549 : FifthStrict.CornerKernel.rawCheck f5549 t5549 c5549.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5549 : StrictCut c5549 := physical c5549 f5549 t5549 check5549
theorem check5713 : FifthStrict.CornerKernel.rawCheck f5713 t5713 c5713.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5713 : StrictCut c5713 := physical c5713 f5713 t5713 check5713
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3551
  · exact area4274
  · exact area4292
  · exact area4690
  · exact area4736
  · exact area5440
  · exact area5549
  · exact area5713
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0213
