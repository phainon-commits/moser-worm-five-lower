import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0882
def c33584 : Cut := ⟨33584,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f33584 : AnnotatedLeaf := [⟨⟨6161644722068029,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13312196407555130,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5476561686380854,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30914641219576716,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16192550002347205,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33584 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)) .done)
def c33762 : Cut := ⟨33762,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f33762 : AnnotatedLeaf := [⟨⟨17555754157215987,[2, 7, 10, 1, 11, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨4405959281606094,[2, 7, 10, 1, 11, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨33250754327009050,[2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1704395493544084,[2, 10, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15140730778552718,[0, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t33762 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))
def c33966 : Cut := ⟨33966,[(66026219018932111,67205258644270184),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33966 : AnnotatedLeaf := [⟨⟨16050253059591961,[0, 2, 7, 10, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5160015491178419,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2883121329862193,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨16921528667746370,[0, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31042675489548991,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33966 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done .done)))) .done)
def c34730 : Cut := ⟨34730,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-5381801554707744,-5112711476972357),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f34730 : AnnotatedLeaf := [⟨⟨7552990033539602,[0, 9, 7, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨15138443310229984,[0, 9, 2, 10, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨11458665905704131,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨21298986704030738,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨16608508084423479,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t34730 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (1,1) .done .done) .done))) .done)
def c2617 : Cut := ⟨2617,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(0,10878787173485113),(-8610882487532389,0),(-8159090380113836,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f2617 : AnnotatedLeaf := [⟨⟨5092655403686058,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9723969555072721,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17148848831942735,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6216916649906927,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25117994825680986,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8757208771638506,[0, 7, 1, 5, 12]⟩,.terminal⟩]
def t2617 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done .done)))))
def c2842 : Cut := ⟨2842,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2842 : AnnotatedLeaf := [⟨⟨19176533730408084,[0, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6692478966114607,[0, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5980237567349725,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17788918624407073,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14228095481386101,[2, 1, 4, 12, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8191329668262344,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t2842 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (1,3) .done .done) .done) (.branch (2,1) (.branch (1,3) .done .done) .done))
def c2908 : Cut := ⟨2908,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f2908 : AnnotatedLeaf := [⟨⟨17060382498674806,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8561167151720621,[0, 9, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨922273505694621,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10000010236547454,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19806624735975147,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15707135909315284,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t2908 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)) .done)
def c4262 : Cut := ⟨4262,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4262 : AnnotatedLeaf := [⟨⟨7876920327974168,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5490235834338413,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9416914329510499,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12447621063205993,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23453136853068816,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13372765629830043,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4262 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done) .done)
def cuts : List Cut := [c33584,c33762,c33966,c34730,c2617,c2842,c2908,c4262]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33584,t33584,c33584.box),(f33762,t33762,c33762.box),(f33966,t33966,c33966.box),(f34730,t34730,c34730.box),(f2617,t2617,c2617.box),(f2842,t2842,c2842.box),(f2908,t2908,c2908.box),(f4262,t4262,c4262.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33584 : FifthStrict.CornerKernel.rawCheck f33584 t33584 c33584.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33584 : StrictCut c33584 := physical c33584 f33584 t33584 check33584
theorem check33762 : FifthStrict.CornerKernel.rawCheck f33762 t33762 c33762.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33762 : StrictCut c33762 := physical c33762 f33762 t33762 check33762
theorem check33966 : FifthStrict.CornerKernel.rawCheck f33966 t33966 c33966.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33966 : StrictCut c33966 := physical c33966 f33966 t33966 check33966
theorem check34730 : FifthStrict.CornerKernel.rawCheck f34730 t34730 c34730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34730 : StrictCut c34730 := physical c34730 f34730 t34730 check34730
theorem check2617 : FifthStrict.CornerKernel.rawCheck f2617 t2617 c2617.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2617 : StrictCut c2617 := physical c2617 f2617 t2617 check2617
theorem check2842 : FifthStrict.CornerKernel.rawCheck f2842 t2842 c2842.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2842 : StrictCut c2842 := physical c2842 f2842 t2842 check2842
theorem check2908 : FifthStrict.CornerKernel.rawCheck f2908 t2908 c2908.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2908 : StrictCut c2908 := physical c2908 f2908 t2908 check2908
theorem check4262 : FifthStrict.CornerKernel.rawCheck f4262 t4262 c4262.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4262 : StrictCut c4262 := physical c4262 f4262 t4262 check4262
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33584
  · exact area33762
  · exact area33966
  · exact area34730
  · exact area2617
  · exact area2842
  · exact area2908
  · exact area4262
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0882
