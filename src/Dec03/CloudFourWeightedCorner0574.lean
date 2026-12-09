import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0574
def c15330 : Cut := ⟨15330,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f15330 : AnnotatedLeaf := [⟨⟨8594426478609164,[0, 6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19464461680837619,[0, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨6926282872395185,[6, 2, 7, 1, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨11434715114367429,[6, 2, 7, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25637707891718537,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15330 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def c15493 : Cut := ⟨15493,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-5381801554707744),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15493 : AnnotatedLeaf := [⟨⟨19772008483937492,[0, 9, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8590907122249665,[0, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4246268056191674,[2, 7, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨10899635391894960,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28548774983654143,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t15493 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done .done) .done))
def c15495 : Cut := ⟨15495,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(0,4079545190056917),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15495 : AnnotatedLeaf := [⟨⟨28558956448411189,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20690946546334058,[2, 7, 10, 1, 3, 4, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6185565603317641,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9258611577787630,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7363513862077416,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15495 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done)
def c15516 : Cut := ⟨15516,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15516 : AnnotatedLeaf := [⟨⟨9712274876354497,[0, 9, 5, 1, 4]⟩,.terminal⟩,⟨⟨3006497471793186,[0, 2, 5, 10, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12571932734645687,[0, 5, 1, 4, 12]⟩,.terminal⟩,⟨⟨8028286599529101,[0, 2, 5, 11, 4]⟩,.terminal⟩,⟨⟨38738602355605463,[0, 2, 5, 1, 7]⟩,.terminal⟩]
def t15516 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def c15761 : Cut := ⟨15761,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f15761 : AnnotatedLeaf := [⟨⟨26350615652762467,[0, 9, 2, 8, 10, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5553060688789437,[0, 9, 7, 8, 10, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4602630319809229,[0, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16837784090829712,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18713503285737090,[0, 7, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t15761 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done))
def c15836 : Cut := ⟨15836,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(5439393586742556,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f15836 : AnnotatedLeaf := [⟨⟨2033675135464164,[9, 2, 1, 3, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨14335113618611380,[9, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨5775782430890418,[0, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12892335902358544,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨37020686950603427,[0, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t15836 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)
def c15866 : Cut := ⟨15866,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2645494405046811),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15866 : AnnotatedLeaf := [⟨⟨6426661894842272,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨25152400669543839,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19944933307088953,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13946698773169269,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6586899393283600,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t15866 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (2,0) .done .done) .done) .done)
def c15951 : Cut := ⟨15951,[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15951 : AnnotatedLeaf := [⟨⟨6853082733146192,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1048794101881586,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18084090812995616,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨784713684256498,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45286912705648041,[0, 9, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15951 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
def cuts : List Cut := [c15330,c15493,c15495,c15516,c15761,c15836,c15866,c15951]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15330,t15330,c15330.box),(f15493,t15493,c15493.box),(f15495,t15495,c15495.box),(f15516,t15516,c15516.box),(f15761,t15761,c15761.box),(f15836,t15836,c15836.box),(f15866,t15866,c15866.box),(f15951,t15951,c15951.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15330 : FifthStrict.CornerKernel.rawCheck f15330 t15330 c15330.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15330 : StrictCut c15330 := physical c15330 f15330 t15330 check15330
theorem check15493 : FifthStrict.CornerKernel.rawCheck f15493 t15493 c15493.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15493 : StrictCut c15493 := physical c15493 f15493 t15493 check15493
theorem check15495 : FifthStrict.CornerKernel.rawCheck f15495 t15495 c15495.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15495 : StrictCut c15495 := physical c15495 f15495 t15495 check15495
theorem check15516 : FifthStrict.CornerKernel.rawCheck f15516 t15516 c15516.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15516 : StrictCut c15516 := physical c15516 f15516 t15516 check15516
theorem check15761 : FifthStrict.CornerKernel.rawCheck f15761 t15761 c15761.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15761 : StrictCut c15761 := physical c15761 f15761 t15761 check15761
theorem check15836 : FifthStrict.CornerKernel.rawCheck f15836 t15836 c15836.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15836 : StrictCut c15836 := physical c15836 f15836 t15836 check15836
theorem check15866 : FifthStrict.CornerKernel.rawCheck f15866 t15866 c15866.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15866 : StrictCut c15866 := physical c15866 f15866 t15866 check15866
theorem check15951 : FifthStrict.CornerKernel.rawCheck f15951 t15951 c15951.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15951 : StrictCut c15951 := physical c15951 f15951 t15951 check15951
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15330
  · exact area15493
  · exact area15495
  · exact area15516
  · exact area15761
  · exact area15836
  · exact area15866
  · exact area15951
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0574
