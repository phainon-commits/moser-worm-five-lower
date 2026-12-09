import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0105
def c15769 : Cut := ⟨15769,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15769 : AnnotatedLeaf := [⟨⟨2834646307137666,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24512573932587962,[0, 9, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26782809463264796,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17927564334937509,[0, 8, 1, 6, 12]⟩,.terminal⟩]
def t15769 : CornerProof.Search := (.branch (1,3) .done .done)
def c15789 : Cut := ⟨15789,[(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f15789 : AnnotatedLeaf := [⟨⟨14362219163472658,[5, 0, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21209775727674487,[4, 12, 0, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17771981558986052,[0, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18713617587794738,[5, 0, 7, 1, 11]⟩,.terminal⟩]
def t15789 : CornerProof.Search := (.branch (2,3) .done .done)
def c16053 : Cut := ⟨16053,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16053 : AnnotatedLeaf := [⟨⟨23982884347935251,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8701447858426175,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33881434239485561,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨5491827592080947,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16053 : CornerProof.Search := (.branch (2,3) .done .done)
def c16054 : Cut := ⟨16054,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16054 : AnnotatedLeaf := [⟨⟨23982884347935251,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8701447858426175,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33881434239485561,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨5491827592080947,[4, 0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16054 : CornerProof.Search := (.branch (2,3) .done .done)
def c16128 : Cut := ⟨16128,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16128 : AnnotatedLeaf := [⟨⟨8285549944440923,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨1858783140168393,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13426877581675967,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨48486383371642651,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t16128 : CornerProof.Search := (.branch (2,0) .done .done)
def c16251 : Cut := ⟨16251,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-5779355685913967,-5439393586742557),(-8610882487532389,-7534522176590841),(-2039772595028460,-1699810495857050),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f16251 : AnnotatedLeaf := [⟨⟨1792688960555450,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1565005410139671,[0, 9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨31001404687693874,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37698494979538939,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t16251 : CornerProof.Search := (.branch (2,0) .done .done)
def c16281 : Cut := ⟨16281,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16281 : AnnotatedLeaf := [⟨⟨11021273355532553,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33442469824957639,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15518303708227393,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12075547149210348,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16281 : CornerProof.Search := (.branch (2,1) .done .done)
def c16302 : Cut := ⟨16302,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-5439393586742557,0),(-6458161865649292,-5919981710178518),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16302 : AnnotatedLeaf := [⟨⟨28595571606631796,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21907934766721349,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5956582572436548,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15597505092138242,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16302 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c15769,c15789,c16053,c16054,c16128,c16251,c16281,c16302]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15769,t15769,c15769.box),(f15789,t15789,c15789.box),(f16053,t16053,c16053.box),(f16054,t16054,c16054.box),(f16128,t16128,c16128.box),(f16251,t16251,c16251.box),(f16281,t16281,c16281.box),(f16302,t16302,c16302.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15769 : FifthStrict.CornerKernel.rawCheck f15769 t15769 c15769.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15769 : StrictCut c15769 := physical c15769 f15769 t15769 check15769
theorem check15789 : FifthStrict.CornerKernel.rawCheck f15789 t15789 c15789.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15789 : StrictCut c15789 := physical c15789 f15789 t15789 check15789
theorem check16053 : FifthStrict.CornerKernel.rawCheck f16053 t16053 c16053.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16053 : StrictCut c16053 := physical c16053 f16053 t16053 check16053
theorem check16054 : FifthStrict.CornerKernel.rawCheck f16054 t16054 c16054.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16054 : StrictCut c16054 := physical c16054 f16054 t16054 check16054
theorem check16128 : FifthStrict.CornerKernel.rawCheck f16128 t16128 c16128.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16128 : StrictCut c16128 := physical c16128 f16128 t16128 check16128
theorem check16251 : FifthStrict.CornerKernel.rawCheck f16251 t16251 c16251.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16251 : StrictCut c16251 := physical c16251 f16251 t16251 check16251
theorem check16281 : FifthStrict.CornerKernel.rawCheck f16281 t16281 c16281.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16281 : StrictCut c16281 := physical c16281 f16281 t16281 check16281
theorem check16302 : FifthStrict.CornerKernel.rawCheck f16302 t16302 c16302.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16302 : StrictCut c16302 := physical c16302 f16302 t16302 check16302
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15769
  · exact area15789
  · exact area16053
  · exact area16054
  · exact area16128
  · exact area16251
  · exact area16281
  · exact area16302
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0105
