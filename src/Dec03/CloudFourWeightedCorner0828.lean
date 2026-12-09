import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0828
def c35157 : Cut := ⟨35157,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,20397725950284586),(-8610882487532389,-7534522176590841),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]⟩
def f35157 : AnnotatedLeaf := [⟨⟨22209643155549885,[2, 7, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨641983515195645,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨49205967367182404,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t35157 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,1) (.branch (2,3) .done (.branch (0,0) .done .done)) .done)))
def c35165 : Cut := ⟨35165,[(66026219018932111,70742377520284405),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f35165 : AnnotatedLeaf := [⟨⟨14030906978966642,[0, 9, 6, 2, 3, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2106412014334676,[0, 2, 7, 10, 3, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55920275044626616,[0, 9, 6, 2, 7, 10, 3, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t35165 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done)
def c2484 : Cut := ⟨2484,[(0,4716158501352293),(120262041784483484,122030601222490594),(0,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-1359848396685640),(0,6458161865649291)]⟩
def f2484 : AnnotatedLeaf := [⟨⟨3231252604593760,[9, 10, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11676238838927666,[9, 8, 5, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22101939390317335,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨35048163204089173,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2484 : CornerProof.Search := (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done) .done)
def c2538 : Cut := ⟨2538,[(2358079250676146,4716158501352293),(113187804032455044,141484755040568805),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(1360757943666382,8610882487532388),(0,10878787173485113),(-4305441243766195,0)]⟩
def f2538 : AnnotatedLeaf := [⟨⟨625749443036309,[0, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨170308699799086,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨3723217825771557,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨67538318069320982,[0, 2, 3, 1, 4]⟩,.terminal⟩]
def t2538 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done))
def c2596 : Cut := ⟨2596,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-3399620991714099,-3059658892542689),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f2596 : AnnotatedLeaf := [⟨⟨18601482208471260,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11425406642312015,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39380634692530875,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2650070494613784,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t2596 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c2611 : Cut := ⟨2611,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f2611 : AnnotatedLeaf := [⟨⟨48135473120856295,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17232725295405915,[4, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6665255318856702,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24140302809022,[2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2611 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done)
def c2670 : Cut := ⟨2670,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4574531321501583),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f2670 : AnnotatedLeaf := [⟨⟨8080097314707350,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5957970761985688,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨48287840776946939,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9731685184287957,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2670 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done) .done)
def c2721 : Cut := ⟨2721,[(66026219018932111,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2721 : AnnotatedLeaf := [⟨⟨7943165267893924,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10656694005986679,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39546595260649834,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13911139503397497,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t2721 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done .done))) (.branch (1,0) .done .done))
def cuts : List Cut := [c35157,c35165,c2484,c2538,c2596,c2611,c2670,c2721]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35157,t35157,c35157.box),(f35165,t35165,c35165.box),(f2484,t2484,c2484.box),(f2538,t2538,c2538.box),(f2596,t2596,c2596.box),(f2611,t2611,c2611.box),(f2670,t2670,c2670.box),(f2721,t2721,c2721.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35157 : FifthStrict.CornerKernel.rawCheck f35157 t35157 c35157.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35157 : StrictCut c35157 := physical c35157 f35157 t35157 check35157
theorem check35165 : FifthStrict.CornerKernel.rawCheck f35165 t35165 c35165.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35165 : StrictCut c35165 := physical c35165 f35165 t35165 check35165
theorem check2484 : FifthStrict.CornerKernel.rawCheck f2484 t2484 c2484.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2484 : StrictCut c2484 := physical c2484 f2484 t2484 check2484
theorem check2538 : FifthStrict.CornerKernel.rawCheck f2538 t2538 c2538.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2538 : StrictCut c2538 := physical c2538 f2538 t2538 check2538
theorem check2596 : FifthStrict.CornerKernel.rawCheck f2596 t2596 c2596.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2596 : StrictCut c2596 := physical c2596 f2596 t2596 check2596
theorem check2611 : FifthStrict.CornerKernel.rawCheck f2611 t2611 c2611.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2611 : StrictCut c2611 := physical c2611 f2611 t2611 check2611
theorem check2670 : FifthStrict.CornerKernel.rawCheck f2670 t2670 c2670.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2670 : StrictCut c2670 := physical c2670 f2670 t2670 check2670
theorem check2721 : FifthStrict.CornerKernel.rawCheck f2721 t2721 c2721.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2721 : StrictCut c2721 := physical c2721 f2721 t2721 check2721
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35157
  · exact area35165
  · exact area2484
  · exact area2538
  · exact area2596
  · exact area2611
  · exact area2670
  · exact area2721
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0828
