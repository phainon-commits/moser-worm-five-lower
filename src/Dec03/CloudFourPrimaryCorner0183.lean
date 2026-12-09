import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0183
def c2071 : Cut := ⟨2071,[(73689976583629588,74279496396298625),(347521929568397128,347742999498148016),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]⟩
def f2071 : AnnotatedLeaf := [⟨⟨37535151526874624,[8, 4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25717097325084672,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8805345185968640,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2071 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)
def c3288 : Cut := ⟨3288,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-14958332363542032,-13598483966856393),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f3288 : AnnotatedLeaf := [⟨⟨32955384777696768,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨23376239810148096,[6, 2, 7, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨15725969450083072,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t3288 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done) .done)
def c4290 : Cut := ⟨4290,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-8839014578456656,-8159090380113836),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4290 : AnnotatedLeaf := [⟨⟨25501058363200000,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨24247744351381760,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22308791323346176,[1, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩]
def t4290 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (1,1) .done .done)))) .done)
def c5195 : Cut := ⟨5195,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8085836269726908,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5195 : AnnotatedLeaf := [⟨⟨18481950545009920,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨23550661259974912,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨30024982232943104,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5195 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done) .done)
def c10421 : Cut := ⟨10421,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f10421 : AnnotatedLeaf := [⟨⟨6606660292225536,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨50521985560040192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14928948185662208,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩]
def t10421 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c11202 : Cut := ⟨11202,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11202 : AnnotatedLeaf := [⟨⟨22920986238434304,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨191050393194240,[4, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨48945557406299392,[1, 4, 0, 9, 6, 2, 7]⟩,.terminal⟩]
def t11202 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) .done .done))) .done))
def c11744 : Cut := ⟨11744,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11744 : AnnotatedLeaf := [⟨⟨29660713185228544,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨25076275277879040,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨17320605574820352,[7, 0, 9, 2, 10, 1]⟩,.terminal⟩]
def t11744 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done) .done)
def c12400 : Cut := ⟨12400,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8296432514638096,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,-141621995322143)]⟩
def f12400 : AnnotatedLeaf := [⟨⟨19832592595269376,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨33484371982194944,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨18740629460463616,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩]
def t12400 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def cuts : List Cut := [c2071,c3288,c4290,c5195,c10421,c11202,c11744,c12400]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2071,t2071,c2071.box),(f3288,t3288,c3288.box),(f4290,t4290,c4290.box),(f5195,t5195,c5195.box),(f10421,t10421,c10421.box),(f11202,t11202,c11202.box),(f11744,t11744,c11744.box),(f12400,t12400,c12400.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2071 : FifthStrict.CornerKernel.rawCheck f2071 t2071 c2071.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2071 : StrictCut c2071 := physical c2071 f2071 t2071 check2071
theorem check3288 : FifthStrict.CornerKernel.rawCheck f3288 t3288 c3288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3288 : StrictCut c3288 := physical c3288 f3288 t3288 check3288
theorem check4290 : FifthStrict.CornerKernel.rawCheck f4290 t4290 c4290.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4290 : StrictCut c4290 := physical c4290 f4290 t4290 check4290
theorem check5195 : FifthStrict.CornerKernel.rawCheck f5195 t5195 c5195.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5195 : StrictCut c5195 := physical c5195 f5195 t5195 check5195
theorem check10421 : FifthStrict.CornerKernel.rawCheck f10421 t10421 c10421.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10421 : StrictCut c10421 := physical c10421 f10421 t10421 check10421
theorem check11202 : FifthStrict.CornerKernel.rawCheck f11202 t11202 c11202.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11202 : StrictCut c11202 := physical c11202 f11202 t11202 check11202
theorem check11744 : FifthStrict.CornerKernel.rawCheck f11744 t11744 c11744.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11744 : StrictCut c11744 := physical c11744 f11744 t11744 check11744
theorem check12400 : FifthStrict.CornerKernel.rawCheck f12400 t12400 c12400.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12400 : StrictCut c12400 := physical c12400 f12400 t12400 check12400
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2071
  · exact area3288
  · exact area4290
  · exact area5195
  · exact area10421
  · exact area11202
  · exact area11744
  · exact area12400
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0183
