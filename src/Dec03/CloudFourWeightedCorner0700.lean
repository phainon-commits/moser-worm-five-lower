import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0700
def c10707 : Cut := ⟨10707,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10707 : AnnotatedLeaf := [⟨⟨38328600698777554,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16039158247690936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7342842628038833,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10346992463420611,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t10707 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done .done))))
def c10832 : Cut := ⟨10832,[(61310060517579817,63668139768255964),(311266461089251372,325414936593308252),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12203292941591015,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f10832 : AnnotatedLeaf := [⟨⟨374682627520220,[2, 10, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨38595417830095209,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6167327472164236,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26920166108148268,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t10832 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c10838 : Cut := ⟨10838,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10838 : AnnotatedLeaf := [⟨⟨3369520895374191,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20997104872573352,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15166350135536963,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32524618134443428,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10838 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c11032 : Cut := ⟨11032,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f11032 : AnnotatedLeaf := [⟨⟨6519970203684046,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5558982099190158,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨52179616595106364,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7799025139947366,[0, 6, 2, 7, 1, 11, 3, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11032 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)
def c11100 : Cut := ⟨11100,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11100 : AnnotatedLeaf := [⟨⟨16132822959725818,[8, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9304868373773269,[0, 9, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24019147236058097,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22600755468370750,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t11100 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done))
def c11112 : Cut := ⟨11112,[(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12801826376100137,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11112 : AnnotatedLeaf := [⟨⟨16855578209256425,[4, 0, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7797398143734185,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33711956690151436,[4, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13692660994785887,[4, 8, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t11112 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done))
def c11754 : Cut := ⟨11754,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def f11754 : AnnotatedLeaf := [⟨⟨23049873541075311,[0, 5, 11, 7, 12]⟩,.terminal⟩,⟨⟨16654195985750445,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8213545673022583,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨24139978838079595,[0, 9, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t11754 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done)))
def c11824 : Cut := ⟨11824,[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11824 : AnnotatedLeaf := [⟨⟨7336542719329076,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10170478832488487,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5560964769451077,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48989607716659294,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11824 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def cuts : List Cut := [c10707,c10832,c10838,c11032,c11100,c11112,c11754,c11824]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10707,t10707,c10707.box),(f10832,t10832,c10832.box),(f10838,t10838,c10838.box),(f11032,t11032,c11032.box),(f11100,t11100,c11100.box),(f11112,t11112,c11112.box),(f11754,t11754,c11754.box),(f11824,t11824,c11824.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10707 : FifthStrict.CornerKernel.rawCheck f10707 t10707 c10707.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10707 : StrictCut c10707 := physical c10707 f10707 t10707 check10707
theorem check10832 : FifthStrict.CornerKernel.rawCheck f10832 t10832 c10832.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10832 : StrictCut c10832 := physical c10832 f10832 t10832 check10832
theorem check10838 : FifthStrict.CornerKernel.rawCheck f10838 t10838 c10838.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10838 : StrictCut c10838 := physical c10838 f10838 t10838 check10838
theorem check11032 : FifthStrict.CornerKernel.rawCheck f11032 t11032 c11032.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11032 : StrictCut c11032 := physical c11032 f11032 t11032 check11032
theorem check11100 : FifthStrict.CornerKernel.rawCheck f11100 t11100 c11100.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11100 : StrictCut c11100 := physical c11100 f11100 t11100 check11100
theorem check11112 : FifthStrict.CornerKernel.rawCheck f11112 t11112 c11112.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11112 : StrictCut c11112 := physical c11112 f11112 t11112 check11112
theorem check11754 : FifthStrict.CornerKernel.rawCheck f11754 t11754 c11754.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11754 : StrictCut c11754 := physical c11754 f11754 t11754 check11754
theorem check11824 : FifthStrict.CornerKernel.rawCheck f11824 t11824 c11824.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11824 : StrictCut c11824 := physical c11824 f11824 t11824 check11824
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10707
  · exact area10832
  · exact area10838
  · exact area11032
  · exact area11100
  · exact area11112
  · exact area11754
  · exact area11824
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0700
