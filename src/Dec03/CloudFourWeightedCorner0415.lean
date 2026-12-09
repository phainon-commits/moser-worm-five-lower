import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0415
def c13400 : Cut := ⟨13400,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(0,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f13400 : AnnotatedLeaf := [⟨⟨23839544307238005,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3235541259653657,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4319199780975807,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20608336447178934,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10002142420757168,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10052829822124361,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13400 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c13442 : Cut := ⟨13442,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f13442 : AnnotatedLeaf := [⟨⟨20108228693543297,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3520317119454055,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2749587580414903,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9948134955793223,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19178564457523261,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16552761231199194,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t13442 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c15420 : Cut := ⟨15420,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15420 : AnnotatedLeaf := [⟨⟨15396770073086331,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7128517986439777,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6639804648700100,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2514332578305589,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14601899582719811,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25776269168676326,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t15420 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15454 : Cut := ⟨15454,[(16506554754733027,18864634005409174),(367860363105478894,396157314113592655),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,14610196726442903),(0,10878787173485113),(8610882487532388,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]⟩
def f15454 : AnnotatedLeaf := [⟨⟨12000385097848484,[0, 9, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35125907151103010,[0, 9, 2, 1, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5947708823845965,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9390783373025499,[0, 9, 2, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1251521153120675,[0, 9, 2, 10, 1, 8, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8341288438984299,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t15454 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c15511 : Cut := ⟨15511,[(73100456770960552,74279496396298625),(350174768725407793,353711887601422013),(0,10611356628042660),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15511 : AnnotatedLeaf := [⟨⟨8490007386743239,[0, 9, 2, 7, 1, 8, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15336644135757174,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23650977918482112,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9154452262806823,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9105888975247367,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6319623358891218,[0, 9, 6, 2, 7, 11]⟩,(.rotate 5 .terminal)⟩]
def t15511 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c15846 : Cut := ⟨15846,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(0,2719696793371278),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f15846 : AnnotatedLeaf := [⟨⟨9084661024216576,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨340880914560186,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18860161909423206,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5539297477708471,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24505165643799903,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13727427068219591,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15846 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c15870 : Cut := ⟨15870,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2199356296744444),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15870 : AnnotatedLeaf := [⟨⟨4312444665445928,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6058037431056535,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20062984883168387,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25399898808188549,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5780782579398304,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10443445670670230,[0, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t15870 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done .done) .done)
def c15881 : Cut := ⟨15881,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f15881 : AnnotatedLeaf := [⟨⟨18422304606192388,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8232558005384455,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20386286935703744,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8021896404024812,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3394760656347804,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13599787430274731,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15881 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c13400,c13442,c15420,c15454,c15511,c15846,c15870,c15881]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13400,t13400,c13400.box),(f13442,t13442,c13442.box),(f15420,t15420,c15420.box),(f15454,t15454,c15454.box),(f15511,t15511,c15511.box),(f15846,t15846,c15846.box),(f15870,t15870,c15870.box),(f15881,t15881,c15881.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13400 : FifthStrict.CornerKernel.rawCheck f13400 t13400 c13400.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13400 : StrictCut c13400 := physical c13400 f13400 t13400 check13400
theorem check13442 : FifthStrict.CornerKernel.rawCheck f13442 t13442 c13442.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13442 : StrictCut c13442 := physical c13442 f13442 t13442 check13442
theorem check15420 : FifthStrict.CornerKernel.rawCheck f15420 t15420 c15420.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15420 : StrictCut c15420 := physical c15420 f15420 t15420 check15420
theorem check15454 : FifthStrict.CornerKernel.rawCheck f15454 t15454 c15454.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15454 : StrictCut c15454 := physical c15454 f15454 t15454 check15454
theorem check15511 : FifthStrict.CornerKernel.rawCheck f15511 t15511 c15511.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15511 : StrictCut c15511 := physical c15511 f15511 t15511 check15511
theorem check15846 : FifthStrict.CornerKernel.rawCheck f15846 t15846 c15846.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15846 : StrictCut c15846 := physical c15846 f15846 t15846 check15846
theorem check15870 : FifthStrict.CornerKernel.rawCheck f15870 t15870 c15870.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15870 : StrictCut c15870 := physical c15870 f15870 t15870 check15870
theorem check15881 : FifthStrict.CornerKernel.rawCheck f15881 t15881 c15881.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15881 : StrictCut c15881 := physical c15881 f15881 t15881 check15881
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13400
  · exact area13442
  · exact area15420
  · exact area15454
  · exact area15511
  · exact area15846
  · exact area15870
  · exact area15881
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0415
