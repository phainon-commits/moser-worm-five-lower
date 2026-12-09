import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0963
def c10684 : Cut := ⟨10684,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10684 : AnnotatedLeaf := [⟨⟨3930433420324080,[4, 7, 2, 1, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5928534370130066,[8, 5, 1, 4, 11]⟩,.terminal⟩,⟨⟨9463468372534715,[4, 0, 8, 12, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19389616682889522,[10, 0, 7, 2, 1, 9, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13556319321589909,[8, 5, 12, 1, 6, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19789221870459640,[4, 0, 8, 5, 12, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t10684 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (2,0) .done .done) (.branch (0,0) .done (.branch (1,0) .done .done)))))
def c10697 : Cut := ⟨10697,[(58951981266903670,60131020892241743),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f10697 : AnnotatedLeaf := [⟨⟨3533002783293835,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10990217170030335,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7231726071148575,[0, 9, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23536746576384107,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5580235769201785,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21185665667869295,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10697 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,2) (.branch (2,1) .done .done) .done))) .done))
def c10779 : Cut := ⟨10779,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-562599032938347),(-5439393586742557,0),(0,2152720621883097)]⟩
def f10779 : AnnotatedLeaf := [⟨⟨11478338781797990,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11328497537011910,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11111694106835107,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6751409540016269,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12566611798301077,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18821042273965579,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t10779 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) (.branch (1,3) .done .done)) .done)) .done)
def c11155 : Cut := ⟨11155,[(0,9432317002704587),(120262041784483484,127336279536511924),(0,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(2152720621883097,8610882487532388)]⟩
def f11155 : AnnotatedLeaf := [⟨⟨1307599759507910,[4, 2, 8, 1, 11, 6]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20717794794217972,[2, 8, 10, 1, 6, 4, 7]⟩,(.cut 4 6 true (.side 4 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4455062064372111,[4, 2, 8, 10, 1, 6]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42473214835299247,[4, 7, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2544175014703615,[2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨559747569827078,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t11155 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) (.branch (1,0) (.branch (0,1) .done .done) .done) (.branch (1,0) .done .done))) .done)
def c11379 : Cut := ⟨11379,[(0,4716158501352293),(254672559073023850,268821034577080730),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,21757574346970226),(533631880135100,12916323731298582),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f11379 : AnnotatedLeaf := [⟨⟨30394627041398652,[0, 7, 12, 1, 5, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨2197592468759991,[0, 12, 9, 5]⟩,.terminal⟩,⟨⟨5423079309683726,[0, 7, 12, 9, 5]⟩,.terminal⟩,⟨⟨14241465897833560,[0, 11, 7, 12, 1, 4]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3343327884540482,[0, 11, 7, 3, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16457501435711522,[0, 11, 2, 12, 9, 5, 10]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t11379 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) (.branch (1,1) .done .done)) .done))
def c11400 : Cut := ⟨11400,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f11400 : AnnotatedLeaf := [⟨⟨9447550633838955,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16071291122812210,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7976148758930492,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17182506772853814,[2, 7, 11, 4, 5, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10977968975301174,[0, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10402127774191288,[0, 9, 2, 7, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11400 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c11877 : Cut := ⟨11877,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f11877 : AnnotatedLeaf := [⟨⟨6613631384990485,[5, 9, 1, 11, 8]⟩,.terminal⟩,⟨⟨9660517861824368,[9, 0, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6387337177045352,[4, 9, 7, 1]⟩,.terminal⟩,⟨⟨21576365062405149,[9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4751518967804757,[9, 2, 7, 10, 1, 4, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23068223583857822,[9, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11877 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done) .done)))
def c12265 : Cut := ⟨12265,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12265 : AnnotatedLeaf := [⟨⟨11167635887018900,[4, 0, 6, 2, 7, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨30572543498998554,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨9122450701783495,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16022582511108,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨779131311167917,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨20399810056447959,[0, 6, 2, 7, 1, 8, 5, 4]⟩,.terminal⟩]
def t12265 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done) .done))
def cuts : List Cut := [c10684,c10697,c10779,c11155,c11379,c11400,c11877,c12265]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10684,t10684,c10684.box),(f10697,t10697,c10697.box),(f10779,t10779,c10779.box),(f11155,t11155,c11155.box),(f11379,t11379,c11379.box),(f11400,t11400,c11400.box),(f11877,t11877,c11877.box),(f12265,t12265,c12265.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10684 : FifthStrict.CornerKernel.rawCheck f10684 t10684 c10684.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10684 : StrictCut c10684 := physical c10684 f10684 t10684 check10684
theorem check10697 : FifthStrict.CornerKernel.rawCheck f10697 t10697 c10697.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10697 : StrictCut c10697 := physical c10697 f10697 t10697 check10697
theorem check10779 : FifthStrict.CornerKernel.rawCheck f10779 t10779 c10779.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10779 : StrictCut c10779 := physical c10779 f10779 t10779 check10779
theorem check11155 : FifthStrict.CornerKernel.rawCheck f11155 t11155 c11155.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11155 : StrictCut c11155 := physical c11155 f11155 t11155 check11155
theorem check11379 : FifthStrict.CornerKernel.rawCheck f11379 t11379 c11379.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11379 : StrictCut c11379 := physical c11379 f11379 t11379 check11379
theorem check11400 : FifthStrict.CornerKernel.rawCheck f11400 t11400 c11400.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11400 : StrictCut c11400 := physical c11400 f11400 t11400 check11400
theorem check11877 : FifthStrict.CornerKernel.rawCheck f11877 t11877 c11877.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11877 : StrictCut c11877 := physical c11877 f11877 t11877 check11877
theorem check12265 : FifthStrict.CornerKernel.rawCheck f12265 t12265 c12265.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12265 : StrictCut c12265 := physical c12265 f12265 t12265 check12265
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10684
  · exact area10697
  · exact area10779
  · exact area11155
  · exact area11379
  · exact area11400
  · exact area11877
  · exact area12265
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0963
