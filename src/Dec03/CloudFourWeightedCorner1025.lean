import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1025
def c31313 : Cut := ⟨31313,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31313 : AnnotatedLeaf := [⟨⟨8832591310480918,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10926700069200782,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨940861914075936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨44226622823444019,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7130817920726279,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31313 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (1,3) (.branch (1,1) (.branch (0,0) .done (.branch (2,2) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done) .done) .done))
def c32138 : Cut := ⟨32138,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-14375133325476136,-12916323731298583),(-4079545190056918,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f32138 : AnnotatedLeaf := [⟨⟨7253058015772347,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨249445520525430,[4, 9, 2, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17507866715338880,[4, 5, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30210080542028011,[4, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16837143244263266,[0, 9, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32138 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done .done)) .done) .done) .done) .done)) .done)
def c6071 : Cut := ⟨6071,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6071 : AnnotatedLeaf := [⟨⟨3808906990942422,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11080314321668282,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨15060239851938967,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨17013246943223236,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18370991150076576,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6723894780078451,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6071 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done))) .done) .done)) .done)
def c6145 : Cut := ⟨6145,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-12916323731298583,-10763603109415486),(-21757574346970227,-10878787173485114),(-17221764975064777,-8687682912409892),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6145 : AnnotatedLeaf := [⟨⟨21877629864684788,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3814640253412050,[2, 10, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19570947816846116,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3093139597928482,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14903142119202892,[0, 9, 2, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8798094385853606,[5, 10, 1, 4, 0]⟩,.terminal⟩]
def t6145 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done))))) (.branch (0,0) .done .done)) .done)
def c6148 : Cut := ⟨6148,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,14148475504056880),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6148 : AnnotatedLeaf := [⟨⟨22740759239587504,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12718487313742929,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3468131211880068,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17987487105766532,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11186616289653035,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3956112877297866,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6148 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) (.branch (2,2) (.branch (2,3) .done .done) .done) .done))))
def c11378 : Cut := ⟨11378,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-8610882487532389,-8072702332061615),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f11378 : AnnotatedLeaf := [⟨⟨5970271857979091,[0, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5529339478500400,[0, 9, 6, 2, 7, 10, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19783688856043844,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10098535583681819,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13655751811775628,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17020006449947151,[0, 9, 2, 7, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t11378 : CornerProof.Search := (.branch (0,0) (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) (.branch (2,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done))))
def c12684 : Cut := ⟨12684,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f12684 : AnnotatedLeaf := [⟨⟨8364080535844792,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8930737491624728,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18196590713490741,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2213085139693029,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13316103501102951,[0, 9, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21036996656171693,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t12684 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (0,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (1,2) (.branch (0,3) .done .done) .done))) .done) .done)) .done)
def c15512 : Cut := ⟨15512,[(56593902016227524,58951981266903670),(28296951008113761,49519664264199081),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f15512 : AnnotatedLeaf := [⟨⟨31581671986041617,[10, 0, 5, 1, 7]⟩,.terminal⟩,⟨⟨9665392495668832,[5, 12, 1, 4, 8]⟩,.terminal⟩,⟨⟨13813696523285722,[0, 5, 6, 12, 1, 7, 10]⟩,.terminal⟩,⟨⟨3004455797934668,[2, 1, 9, 7, 10, 0]⟩,.terminal⟩,⟨⟨4674253343774397,[5, 12, 1, 9, 7, 4, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9318123891222696,[11, 2, 1, 7, 10]⟩,.terminal⟩]
def t15512 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (2,1) (.branch (1,2) (.branch (1,1) .done .done) .done) (.branch (1,0) (.branch (1,2) (.branch (1,1) .done .done) .done) .done))) .done)
def cuts : List Cut := [c31313,c32138,c6071,c6145,c6148,c11378,c12684,c15512]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31313,t31313,c31313.box),(f32138,t32138,c32138.box),(f6071,t6071,c6071.box),(f6145,t6145,c6145.box),(f6148,t6148,c6148.box),(f11378,t11378,c11378.box),(f12684,t12684,c12684.box),(f15512,t15512,c15512.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31313 : FifthStrict.CornerKernel.rawCheck f31313 t31313 c31313.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31313 : StrictCut c31313 := physical c31313 f31313 t31313 check31313
theorem check32138 : FifthStrict.CornerKernel.rawCheck f32138 t32138 c32138.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32138 : StrictCut c32138 := physical c32138 f32138 t32138 check32138
theorem check6071 : FifthStrict.CornerKernel.rawCheck f6071 t6071 c6071.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6071 : StrictCut c6071 := physical c6071 f6071 t6071 check6071
theorem check6145 : FifthStrict.CornerKernel.rawCheck f6145 t6145 c6145.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6145 : StrictCut c6145 := physical c6145 f6145 t6145 check6145
theorem check6148 : FifthStrict.CornerKernel.rawCheck f6148 t6148 c6148.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6148 : StrictCut c6148 := physical c6148 f6148 t6148 check6148
theorem check11378 : FifthStrict.CornerKernel.rawCheck f11378 t11378 c11378.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11378 : StrictCut c11378 := physical c11378 f11378 t11378 check11378
theorem check12684 : FifthStrict.CornerKernel.rawCheck f12684 t12684 c12684.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12684 : StrictCut c12684 := physical c12684 f12684 t12684 check12684
theorem check15512 : FifthStrict.CornerKernel.rawCheck f15512 t15512 c15512.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15512 : StrictCut c15512 := physical c15512 f15512 t15512 check15512
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31313
  · exact area32138
  · exact area6071
  · exact area6145
  · exact area6148
  · exact area11378
  · exact area12684
  · exact area15512
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1025
