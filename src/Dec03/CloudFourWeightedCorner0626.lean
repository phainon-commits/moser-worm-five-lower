import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0626
def c28967 : Cut := ⟨28967,[(73100456770960552,75458536021636699),(35371188760142201,37139748198149311),(3537118876014220,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f28967 : AnnotatedLeaf := [⟨⟨15564216933650916,[5, 2, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5858404677020623,[5, 2, 10, 1, 7, 4, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨22646061414992476,[4, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7182253351926493,[4, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11772891563308184,[5, 10, 1, 7, 4, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨9033766097029241,[0, 5, 2, 6, 1, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t28967 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c29071 : Cut := ⟨29071,[(61310060517579817,63668139768255964),(84890853024341283,88427971900355503),(5305678314021330,5747818173523107),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f29071 : AnnotatedLeaf := [⟨⟨9973960397496416,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17064087034581507,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨3675073845075026,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7104997523054668,[5, 10, 1, 11, 7, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨11775786693321440,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨22463688544398875,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.rotate 6 .terminal)⟩]
def t29071 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c29373 : Cut := ⟨29373,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29373 : AnnotatedLeaf := [⟨⟨22010339272373162,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1552227869334490,[0, 7, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22312980951159678,[8, 1, 3, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11303187451221276,[0, 9, 2, 10, 1, 11, 3, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1155411598884015,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13723446894955312,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t29373 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)
def c29500 : Cut := ⟨29500,[(60131020892241743,61310060517579817),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f29500 : AnnotatedLeaf := [⟨⟨13397679700456611,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5497681478962994,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6982215706269682,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13191798616268888,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3588972009786324,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29399246526183435,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t29500 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))
def c29529 : Cut := ⟨29529,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f29529 : AnnotatedLeaf := [⟨⟨5282021242515602,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9992335516321652,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20599291973539739,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5394063523427582,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23669765999378779,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7120115782744578,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t29529 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
def c29544 : Cut := ⟨29544,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29544 : AnnotatedLeaf := [⟨⟨7227544799598607,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3784295219079905,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13843419560280150,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3867198706082543,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30476027828065381,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12859107924821348,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29544 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c29649 : Cut := ⟨29649,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(-19037877553598949,-16318180760227671),(0,1076360310941548),(-19037877553598949,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f29649 : AnnotatedLeaf := [⟨⟨35517562584610894,[4, 9, 2, 7, 10, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨109134324646985,[2, 1, 8, 4, 9, 6]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1631916290523440,[2, 1, 5, 9, 6]⟩,.terminal⟩,⟨⟨16255463055356156,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17837129694446871,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨706388088343587,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t29649 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) .done .done) .done))
def c29970 : Cut := ⟨29970,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f29970 : AnnotatedLeaf := [⟨⟨22203253304283384,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1791632884457230,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨764432281780989,[0, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11760297120849453,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨32920987719868462,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2616990726688416,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t29970 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c28967,c29071,c29373,c29500,c29529,c29544,c29649,c29970]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28967,t28967,c28967.box),(f29071,t29071,c29071.box),(f29373,t29373,c29373.box),(f29500,t29500,c29500.box),(f29529,t29529,c29529.box),(f29544,t29544,c29544.box),(f29649,t29649,c29649.box),(f29970,t29970,c29970.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28967 : FifthStrict.CornerKernel.rawCheck f28967 t28967 c28967.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28967 : StrictCut c28967 := physical c28967 f28967 t28967 check28967
theorem check29071 : FifthStrict.CornerKernel.rawCheck f29071 t29071 c29071.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29071 : StrictCut c29071 := physical c29071 f29071 t29071 check29071
theorem check29373 : FifthStrict.CornerKernel.rawCheck f29373 t29373 c29373.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29373 : StrictCut c29373 := physical c29373 f29373 t29373 check29373
theorem check29500 : FifthStrict.CornerKernel.rawCheck f29500 t29500 c29500.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29500 : StrictCut c29500 := physical c29500 f29500 t29500 check29500
theorem check29529 : FifthStrict.CornerKernel.rawCheck f29529 t29529 c29529.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29529 : StrictCut c29529 := physical c29529 f29529 t29529 check29529
theorem check29544 : FifthStrict.CornerKernel.rawCheck f29544 t29544 c29544.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29544 : StrictCut c29544 := physical c29544 f29544 t29544 check29544
theorem check29649 : FifthStrict.CornerKernel.rawCheck f29649 t29649 c29649.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29649 : StrictCut c29649 := physical c29649 f29649 t29649 check29649
theorem check29970 : FifthStrict.CornerKernel.rawCheck f29970 t29970 c29970.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29970 : StrictCut c29970 := physical c29970 f29970 t29970 check29970
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28967
  · exact area29071
  · exact area29373
  · exact area29500
  · exact area29529
  · exact area29544
  · exact area29649
  · exact area29970
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0626
