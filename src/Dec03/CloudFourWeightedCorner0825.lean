import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0825
def c31328 : Cut := ⟨31328,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31328 : AnnotatedLeaf := [⟨⟨28931099290473311,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35870474739474812,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7256020007979812,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31328 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done))
def c31334 : Cut := ⟨31334,[(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31334 : AnnotatedLeaf := [⟨⟨24801447086991066,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18923806491126830,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28332340459810039,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t31334 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)) .done)
def c31346 : Cut := ⟨31346,[(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31346 : AnnotatedLeaf := [⟨⟨24834265790253235,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37617030915117706,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9606297332556994,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t31346 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done .done) .done))))
def c31784 : Cut := ⟨31784,[(58951981266903670,61310060517579817),(339563412097365133,346637649849393573),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31784 : AnnotatedLeaf := [⟨⟨30434006186647037,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18188932810880951,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23434655040399947,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31784 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)) .done)
def c31848 : Cut := ⟨31848,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6727251943384680,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31848 : AnnotatedLeaf := [⟨⟨33673596575446926,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28364649211479200,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10019348251001808,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31848 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))) .done)
def c31921 : Cut := ⟨31921,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31921 : AnnotatedLeaf := [⟨⟨20319565546406008,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20719336034096849,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨31018692457425078,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31921 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done))
def c31938 : Cut := ⟨31938,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31938 : AnnotatedLeaf := [⟨⟨17811361682646126,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34858316015438800,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19387916339843009,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31938 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)) .done)
def c32037 : Cut := ⟨32037,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f32037 : AnnotatedLeaf := [⟨⟨17469797734152054,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31182849528533861,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23404946775242020,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32037 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done .done) .done)) .done))
def cuts : List Cut := [c31328,c31334,c31346,c31784,c31848,c31921,c31938,c32037]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31328,t31328,c31328.box),(f31334,t31334,c31334.box),(f31346,t31346,c31346.box),(f31784,t31784,c31784.box),(f31848,t31848,c31848.box),(f31921,t31921,c31921.box),(f31938,t31938,c31938.box),(f32037,t32037,c32037.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31328 : FifthStrict.CornerKernel.rawCheck f31328 t31328 c31328.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31328 : StrictCut c31328 := physical c31328 f31328 t31328 check31328
theorem check31334 : FifthStrict.CornerKernel.rawCheck f31334 t31334 c31334.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31334 : StrictCut c31334 := physical c31334 f31334 t31334 check31334
theorem check31346 : FifthStrict.CornerKernel.rawCheck f31346 t31346 c31346.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31346 : StrictCut c31346 := physical c31346 f31346 t31346 check31346
theorem check31784 : FifthStrict.CornerKernel.rawCheck f31784 t31784 c31784.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31784 : StrictCut c31784 := physical c31784 f31784 t31784 check31784
theorem check31848 : FifthStrict.CornerKernel.rawCheck f31848 t31848 c31848.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31848 : StrictCut c31848 := physical c31848 f31848 t31848 check31848
theorem check31921 : FifthStrict.CornerKernel.rawCheck f31921 t31921 c31921.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31921 : StrictCut c31921 := physical c31921 f31921 t31921 check31921
theorem check31938 : FifthStrict.CornerKernel.rawCheck f31938 t31938 c31938.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31938 : StrictCut c31938 := physical c31938 f31938 t31938 check31938
theorem check32037 : FifthStrict.CornerKernel.rawCheck f32037 t32037 c32037.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32037 : StrictCut c32037 := physical c32037 f32037 t32037 check32037
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31328
  · exact area31334
  · exact area31346
  · exact area31784
  · exact area31848
  · exact area31921
  · exact area31938
  · exact area32037
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0825
