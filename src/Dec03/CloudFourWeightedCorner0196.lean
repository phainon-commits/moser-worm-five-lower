import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0196
def c11036 : Cut := ⟨11036,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,10611356628042660),(-4079545190056918,-2719696793371279),(-8072702332061615,-7534522176590841),(-5439393586742557,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f11036 : AnnotatedLeaf := [⟨⟨3629752216128307,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27449285048618058,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16220325410822984,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23912272901664343,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨63395406606835,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨782563054087405,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t11036 : CornerProof.Search := (.branch (1,3) .done .done)
def c11200 : Cut := ⟨11200,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11200 : AnnotatedLeaf := [⟨⟨2680555036232281,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨9196451463837394,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12907685611040503,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7563649441368039,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16806684626541478,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22902567858908238,[2, 7, 10, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11200 : CornerProof.Search := (.branch (1,3) .done .done)
def c11219 : Cut := ⟨11219,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11219 : AnnotatedLeaf := [⟨⟨9036267711485188,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4524706445061003,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3172687647751559,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3386321408268188,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29261297997744047,[2, 7, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22676312827617949,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 2 6 true (.side 8 true) .terminal .terminal))⟩]
def t11219 : CornerProof.Search := (.branch (1,3) .done .done)
def c11487 : Cut := ⟨11487,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11487 : AnnotatedLeaf := [⟨⟨14584315007758765,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18168138646566268,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3929794917983310,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12810901453608460,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13280538191844942,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9283905820166188,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11487 : CornerProof.Search := (.branch (0,0) .done .done)
def c11491 : Cut := ⟨11491,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f11491 : AnnotatedLeaf := [⟨⟨6598722446012533,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17807317432373430,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24393647485433307,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6899057128567995,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13291259483855398,[4, 0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3067590061685269,[4, 0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11491 : CornerProof.Search := (.branch (2,3) .done .done)
def c11493 : Cut := ⟨11493,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-964582409342093)]⟩
def f11493 : AnnotatedLeaf := [⟨⟨677769190570094,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨1269165393038750,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨16480330971765233,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25968376325616887,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14339826127543693,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13322126029393276,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11493 : CornerProof.Search := (.branch (1,0) .done .done)
def c11599 : Cut := ⟨11599,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,7074237752028440),(-6459279884256787,-6119317785085377),(-6458161865649292,-5919981710178518),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f11599 : AnnotatedLeaf := [⟨⟨17635100106295576,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4853836648909591,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨259346810416895,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26839739555805733,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨14158714552895020,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8310856363605118,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t11599 : CornerProof.Search := (.branch (1,0) .done .done)
def c12329 : Cut := ⟨12329,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12329 : AnnotatedLeaf := [⟨⟨10366949102299835,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨586621593052090,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21806240366852539,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15789733336136271,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10440481715214186,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13067567924373012,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t12329 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c11036,c11200,c11219,c11487,c11491,c11493,c11599,c12329]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11036,t11036,c11036.box),(f11200,t11200,c11200.box),(f11219,t11219,c11219.box),(f11487,t11487,c11487.box),(f11491,t11491,c11491.box),(f11493,t11493,c11493.box),(f11599,t11599,c11599.box),(f12329,t12329,c12329.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11036 : FifthStrict.CornerKernel.rawCheck f11036 t11036 c11036.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11036 : StrictCut c11036 := physical c11036 f11036 t11036 check11036
theorem check11200 : FifthStrict.CornerKernel.rawCheck f11200 t11200 c11200.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11200 : StrictCut c11200 := physical c11200 f11200 t11200 check11200
theorem check11219 : FifthStrict.CornerKernel.rawCheck f11219 t11219 c11219.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11219 : StrictCut c11219 := physical c11219 f11219 t11219 check11219
theorem check11487 : FifthStrict.CornerKernel.rawCheck f11487 t11487 c11487.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11487 : StrictCut c11487 := physical c11487 f11487 t11487 check11487
theorem check11491 : FifthStrict.CornerKernel.rawCheck f11491 t11491 c11491.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11491 : StrictCut c11491 := physical c11491 f11491 t11491 check11491
theorem check11493 : FifthStrict.CornerKernel.rawCheck f11493 t11493 c11493.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11493 : StrictCut c11493 := physical c11493 f11493 t11493 check11493
theorem check11599 : FifthStrict.CornerKernel.rawCheck f11599 t11599 c11599.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11599 : StrictCut c11599 := physical c11599 f11599 t11599 check11599
theorem check12329 : FifthStrict.CornerKernel.rawCheck f12329 t12329 c12329.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12329 : StrictCut c12329 := physical c12329 f12329 t12329 check12329
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11036
  · exact area11200
  · exact area11219
  · exact area11487
  · exact area11491
  · exact area11493
  · exact area11599
  · exact area12329
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0196
