import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0765
def c10721 : Cut := ⟨10721,[(60131020892241743,61310060517579817),(205152894808824767,212227132560853208),(0,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f10721 : AnnotatedLeaf := [⟨⟨2676684966971692,[0, 7, 8, 3, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3812268045358727,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5775791293974485,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18249978995743567,[0, 2, 10, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30806227254697327,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10736643481182135,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10721 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,2) (.branch (1,0) .done .done) .done) .done))
def c10829 : Cut := ⟨10829,[(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10829 : AnnotatedLeaf := [⟨⟨7671093294858894,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2828646074116774,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5506849294594846,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18954652329521834,[0, 9, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21087702669384457,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16008650375451128,[0, 9, 6, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t10829 : CornerProof.Search := (.branch (0,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done .done))))
def c11272 : Cut := ⟨11272,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-19037877553598949,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f11272 : AnnotatedLeaf := [⟨⟨16794856156307370,[2, 7, 1, 11, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2249066092682637,[2, 7, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12304821082784138,[2, 7, 10, 1, 5, 12, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2125106566580694,[2, 7, 1, 8, 4, 12, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9175811646889140,[4, 0, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29407932492683955,[4, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t11272 : CornerProof.Search := (.branch (0,0) (.branch (1,1) .done .done) (.branch (1,3) (.branch (1,0) .done .done) .done))
def c11304 : Cut := ⟨11304,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11304 : AnnotatedLeaf := [⟨⟨7926519891596923,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨933987620538705,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10698606377658346,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨24772977804878005,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨464607334810024,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27260895008445930,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11304 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
def c11364 : Cut := ⟨11364,[(63668139768255964,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f11364 : AnnotatedLeaf := [⟨⟨24884263719625722,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8846070971636334,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12479484210681761,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6253341535050059,[0, 9, 6, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17493004008934152,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2101429591999906,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11364 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))
def c11495 : Cut := ⟨11495,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(1768559438007110,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,-201298653552474)]⟩
def f11495 : AnnotatedLeaf := [⟨⟨1524644726739929,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12367313607674283,[0, 9, 6, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8735446000387557,[0, 6, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15412538796677621,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22523470190543720,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11494180715904823,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t11495 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c11510 : Cut := ⟨11510,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(1768559438007110,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-3229080932824647,0)]⟩
def f11510 : AnnotatedLeaf := [⟨⟨6919124022485111,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18350862653815615,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨4502482806720502,[6, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27510782718915631,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2650423288594193,[6, 2, 7, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12123918547396881,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11510 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
def c11657 : Cut := ⟨11657,[(56593902016227524,58951981266903670),(339563412097365133,367860363105478894),(0,7074237752028440),(-8159090380113836,0),(-15069044353181680,-12916323731298583),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11657 : AnnotatedLeaf := [⟨⟨7680902278962495,[0, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6777424493191783,[2, 10, 1, 0, 6]⟩,.terminal⟩,⟨⟨8846793357862635,[0, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨387530928882747,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨588609806773406,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47776333172254868,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t11657 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))
def cuts : List Cut := [c10721,c10829,c11272,c11304,c11364,c11495,c11510,c11657]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10721,t10721,c10721.box),(f10829,t10829,c10829.box),(f11272,t11272,c11272.box),(f11304,t11304,c11304.box),(f11364,t11364,c11364.box),(f11495,t11495,c11495.box),(f11510,t11510,c11510.box),(f11657,t11657,c11657.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10721 : FifthStrict.CornerKernel.rawCheck f10721 t10721 c10721.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10721 : StrictCut c10721 := physical c10721 f10721 t10721 check10721
theorem check10829 : FifthStrict.CornerKernel.rawCheck f10829 t10829 c10829.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10829 : StrictCut c10829 := physical c10829 f10829 t10829 check10829
theorem check11272 : FifthStrict.CornerKernel.rawCheck f11272 t11272 c11272.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11272 : StrictCut c11272 := physical c11272 f11272 t11272 check11272
theorem check11304 : FifthStrict.CornerKernel.rawCheck f11304 t11304 c11304.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11304 : StrictCut c11304 := physical c11304 f11304 t11304 check11304
theorem check11364 : FifthStrict.CornerKernel.rawCheck f11364 t11364 c11364.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11364 : StrictCut c11364 := physical c11364 f11364 t11364 check11364
theorem check11495 : FifthStrict.CornerKernel.rawCheck f11495 t11495 c11495.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11495 : StrictCut c11495 := physical c11495 f11495 t11495 check11495
theorem check11510 : FifthStrict.CornerKernel.rawCheck f11510 t11510 c11510.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11510 : StrictCut c11510 := physical c11510 f11510 t11510 check11510
theorem check11657 : FifthStrict.CornerKernel.rawCheck f11657 t11657 c11657.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11657 : StrictCut c11657 := physical c11657 f11657 t11657 check11657
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10721
  · exact area10829
  · exact area11272
  · exact area11304
  · exact area11364
  · exact area11495
  · exact area11510
  · exact area11657
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0765
