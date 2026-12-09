import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0005
def c4356 : Cut := ⟨4356,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4356 : AnnotatedLeaf := [⟨⟨17674194215729813,[9, 0, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨54383399822198122,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4356 : CornerProof.Search := (.branch (2,3) .done .done)
def c5433 : Cut := ⟨5433,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f5433 : AnnotatedLeaf := [⟨⟨28257042147537849,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43800551890390086,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5433 : CornerProof.Search := (.branch (2,3) .done .done)
def c5706 : Cut := ⟨5706,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5706 : AnnotatedLeaf := [⟨⟨33358270670439508,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38699323367488427,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5706 : CornerProof.Search := (.branch (2,1) .done .done)
def c5938 : Cut := ⟨5938,[(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f5938 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5938 : CornerProof.Search := (.branch (1,0) .done .done)
def c5989 : Cut := ⟨5989,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f5989 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5989 : CornerProof.Search := (.branch (1,0) .done .done)
def c5991 : Cut := ⟨5991,[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f5991 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5991 : CornerProof.Search := (.branch (1,0) .done .done)
def c6038 : Cut := ⟨6038,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6038 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6038 : CornerProof.Search := (.branch (1,0) .done .done)
def c6039 : Cut := ⟨6039,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f6039 : AnnotatedLeaf := [⟨⟨43479868287093166,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28577725750834769,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6039 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c4356,c5433,c5706,c5938,c5989,c5991,c6038,c6039]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4356,t4356,c4356.box),(f5433,t5433,c5433.box),(f5706,t5706,c5706.box),(f5938,t5938,c5938.box),(f5989,t5989,c5989.box),(f5991,t5991,c5991.box),(f6038,t6038,c6038.box),(f6039,t6039,c6039.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4356 : FifthStrict.CornerKernel.rawCheck f4356 t4356 c4356.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4356 : StrictCut c4356 := physical c4356 f4356 t4356 check4356
theorem check5433 : FifthStrict.CornerKernel.rawCheck f5433 t5433 c5433.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5433 : StrictCut c5433 := physical c5433 f5433 t5433 check5433
theorem check5706 : FifthStrict.CornerKernel.rawCheck f5706 t5706 c5706.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5706 : StrictCut c5706 := physical c5706 f5706 t5706 check5706
theorem check5938 : FifthStrict.CornerKernel.rawCheck f5938 t5938 c5938.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5938 : StrictCut c5938 := physical c5938 f5938 t5938 check5938
theorem check5989 : FifthStrict.CornerKernel.rawCheck f5989 t5989 c5989.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5989 : StrictCut c5989 := physical c5989 f5989 t5989 check5989
theorem check5991 : FifthStrict.CornerKernel.rawCheck f5991 t5991 c5991.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5991 : StrictCut c5991 := physical c5991 f5991 t5991 check5991
theorem check6038 : FifthStrict.CornerKernel.rawCheck f6038 t6038 c6038.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6038 : StrictCut c6038 := physical c6038 f6038 t6038 check6038
theorem check6039 : FifthStrict.CornerKernel.rawCheck f6039 t6039 c6039.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6039 : StrictCut c6039 := physical c6039 f6039 t6039 check6039
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4356
  · exact area5433
  · exact area5706
  · exact area5938
  · exact area5989
  · exact area5991
  · exact area6038
  · exact area6039
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0005
