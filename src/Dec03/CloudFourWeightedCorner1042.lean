import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1042
def c7815 : Cut := ⟨7815,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,6458161865649291)]⟩
def f7815 : AnnotatedLeaf := [⟨⟨15359980332514347,[2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11865466392461441,[2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29832971459100699,[2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12612354739017533,[9, 7, 10, 1, 11, 4, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2386821114833914,[5, 9, 7, 1, 11]⟩,.terminal⟩]
def t7815 : CornerProof.Search := (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) (.branch (2,0) (.branch (1,0) (.branch (0,1) (.branch (2,3) .done .done) .done) (.branch (2,1) (.branch (0,3) .done .done) .done)) (.branch (1,0) .done .done)))
def c10679 : Cut := ⟨10679,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10679 : AnnotatedLeaf := [⟨⟨3663092400231868,[0, 8, 5, 12, 1, 10]⟩,.terminal⟩,⟨⟨6050067362802849,[4, 7, 2, 1, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35866207812852470,[4, 0, 8, 5, 12, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15121833545522917,[2, 1, 9, 6, 10, 11]⟩,.terminal⟩,⟨⟨11356392916517830,[2, 1, 4, 11, 7]⟩,.terminal⟩]
def t10679 : CornerProof.Search := (.branch (0,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done)) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) (.branch (2,3) .done (.branch (1,0) .done .done)))))
def c11901 : Cut := ⟨11901,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11901 : AnnotatedLeaf := [⟨⟨37045529131423908,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15988319269224052,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2055415850389546,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10391363460897296,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6576966325993133,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t11901 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (2,0) (.branch (1,1) .done .done) (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done .done)) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done))))) .done) .done)
def c13141 : Cut := ⟨13141,[(66026219018932111,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(13598483966856391,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,19037877553598947),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]⟩
def f13141 : AnnotatedLeaf := [⟨⟨15496442298887415,[2, 7, 1, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨37699717652794574,[2, 7, 11, 1, 0, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨771139114403663,[0, 2, 7, 3, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18046463562368109,[0, 6, 7, 11, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43831409474172,[0, 2, 7, 11, 1, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t13141 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) (.branch (1,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done))))
def c17201 : Cut := ⟨17201,[(58951981266903670,61310060517579817),(148558992792597245,169781706048682566),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-10878787173485114),(-16882850007842727,-9061266229275470),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f17201 : AnnotatedLeaf := [⟨⟨26354017518127613,[0, 8, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4599442424394027,[0, 8, 5, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27550285556658351,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13412284405673812,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨141564133074131,[0, 7, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t17201 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (1,0) (.branch (0,0) .done .done) (.branch (2,3) .done (.branch (1,2) (.branch (0,0) .done .done) .done))) .done) (.branch (1,0) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))
def c18159 : Cut := ⟨18159,[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-20397725950284588,-19037877553598949),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f18159 : AnnotatedLeaf := [⟨⟨6750190037294771,[4, 7, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40975612170680247,[2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7580821991006375,[2, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5272749231602772,[4, 7, 9, 1, 6]⟩,.terminal⟩,⟨⟨11478220607343768,[2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t18159 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (0,0) .done (.branch (1,1) (.branch (0,3) (.branch (2,2) (.branch (2,0) .done .done) .done) .done) .done)) .done) (.branch (2,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))
def c18288 : Cut := ⟨18288,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(4421398595017775,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f18288 : AnnotatedLeaf := [⟨⟨6301788239675703,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18887347077925895,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22541343067938511,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9544251060346726,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14782864592041099,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t18288 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) (.branch (0,0) .done (.branch (2,3) (.branch (1,2) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)))))
def c18639 : Cut := ⟨18639,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(-16998104958570491,-16318180760227671),(-7534522176590841,-6996342021120067),(-16998104958570491,-16318180760227671),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18639 : AnnotatedLeaf := [⟨⟨1078376193113977,[4, 0, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨1725791337043193,[4, 0, 6, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨8801218145811526,[4, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨17007835400903152,[4, 0, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨43444372961056086,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t18639 : CornerProof.Search := (.branch (0,1) (.branch (1,3) (.branch (0,0) .done (.branch (1,1) .done (.branch (1,2) (.branch (0,3) .done .done) .done))) (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,2) .done .done)) .done) .done)) .done)
def cuts : List Cut := [c7815,c10679,c11901,c13141,c17201,c18159,c18288,c18639]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7815,t7815,c7815.box),(f10679,t10679,c10679.box),(f11901,t11901,c11901.box),(f13141,t13141,c13141.box),(f17201,t17201,c17201.box),(f18159,t18159,c18159.box),(f18288,t18288,c18288.box),(f18639,t18639,c18639.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7815 : FifthStrict.CornerKernel.rawCheck f7815 t7815 c7815.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7815 : StrictCut c7815 := physical c7815 f7815 t7815 check7815
theorem check10679 : FifthStrict.CornerKernel.rawCheck f10679 t10679 c10679.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10679 : StrictCut c10679 := physical c10679 f10679 t10679 check10679
theorem check11901 : FifthStrict.CornerKernel.rawCheck f11901 t11901 c11901.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11901 : StrictCut c11901 := physical c11901 f11901 t11901 check11901
theorem check13141 : FifthStrict.CornerKernel.rawCheck f13141 t13141 c13141.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13141 : StrictCut c13141 := physical c13141 f13141 t13141 check13141
theorem check17201 : FifthStrict.CornerKernel.rawCheck f17201 t17201 c17201.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17201 : StrictCut c17201 := physical c17201 f17201 t17201 check17201
theorem check18159 : FifthStrict.CornerKernel.rawCheck f18159 t18159 c18159.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18159 : StrictCut c18159 := physical c18159 f18159 t18159 check18159
theorem check18288 : FifthStrict.CornerKernel.rawCheck f18288 t18288 c18288.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18288 : StrictCut c18288 := physical c18288 f18288 t18288 check18288
theorem check18639 : FifthStrict.CornerKernel.rawCheck f18639 t18639 c18639.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18639 : StrictCut c18639 := physical c18639 f18639 t18639 check18639
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7815
  · exact area10679
  · exact area11901
  · exact area13141
  · exact area17201
  · exact area18159
  · exact area18288
  · exact area18639
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1042
