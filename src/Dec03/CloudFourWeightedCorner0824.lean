import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0824
def c30778 : Cut := ⟨30778,[(11790396253380733,14148475504056880),(134410517288540364,136179076726547474),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30778 : AnnotatedLeaf := [⟨⟨32776977591764713,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6233419634164546,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33047196811998675,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t30778 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done) .done)
def c30810 : Cut := ⟨30810,[(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(0,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8529936589269883)]⟩
def f30810 : AnnotatedLeaf := [⟨⟨431063227284068,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨33691661270157046,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨37934869540486820,[4, 0, 8, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t30810 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done) .done)
def c30842 : Cut := ⟨30842,[(14148475504056880,16506554754733027),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30842 : AnnotatedLeaf := [⟨⟨2636448510864072,[0, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37372109602940986,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨32049035924122877,[0, 2, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t30842 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) (.branch (1,2) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done))
def c30864 : Cut := ⟨30864,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6467592042981034),(9518938776799473,10878787173485113),(-15069044353181680,-12916323731298583),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f30864 : AnnotatedLeaf := [⟨⟨19778863519259094,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50347643563663692,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1931086955005148,[0, 9, 2, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t30864 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)) .done)
def c31088 : Cut := ⟨31088,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f31088 : AnnotatedLeaf := [⟨⟨27016491519920174,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10765625178853752,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34275477339154008,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31088 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (1,1) (.branch (0,1) (.branch (0,0) .done .done) .done) .done) .done))
def c31209 : Cut := ⟨31209,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31209 : AnnotatedLeaf := [⟨⟨38761594570211282,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24185307052082430,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9110692415634222,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31209 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done)
def c31222 : Cut := ⟨31222,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31222 : AnnotatedLeaf := [⟨⟨64831468282982388,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1509197810854415,[2, 7, 10, 1, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨5716927944091132,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31222 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))
def c31244 : Cut := ⟨31244,[(61310060517579817,62489100142917890),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5381801554707744,-4843621399236970),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31244 : AnnotatedLeaf := [⟨⟨23053374459281644,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨20222009796257007,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28782209782389284,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31244 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done) .done)
def cuts : List Cut := [c30778,c30810,c30842,c30864,c31088,c31209,c31222,c31244]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30778,t30778,c30778.box),(f30810,t30810,c30810.box),(f30842,t30842,c30842.box),(f30864,t30864,c30864.box),(f31088,t31088,c31088.box),(f31209,t31209,c31209.box),(f31222,t31222,c31222.box),(f31244,t31244,c31244.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30778 : FifthStrict.CornerKernel.rawCheck f30778 t30778 c30778.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30778 : StrictCut c30778 := physical c30778 f30778 t30778 check30778
theorem check30810 : FifthStrict.CornerKernel.rawCheck f30810 t30810 c30810.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30810 : StrictCut c30810 := physical c30810 f30810 t30810 check30810
theorem check30842 : FifthStrict.CornerKernel.rawCheck f30842 t30842 c30842.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30842 : StrictCut c30842 := physical c30842 f30842 t30842 check30842
theorem check30864 : FifthStrict.CornerKernel.rawCheck f30864 t30864 c30864.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30864 : StrictCut c30864 := physical c30864 f30864 t30864 check30864
theorem check31088 : FifthStrict.CornerKernel.rawCheck f31088 t31088 c31088.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31088 : StrictCut c31088 := physical c31088 f31088 t31088 check31088
theorem check31209 : FifthStrict.CornerKernel.rawCheck f31209 t31209 c31209.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31209 : StrictCut c31209 := physical c31209 f31209 t31209 check31209
theorem check31222 : FifthStrict.CornerKernel.rawCheck f31222 t31222 c31222.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31222 : StrictCut c31222 := physical c31222 f31222 t31222 check31222
theorem check31244 : FifthStrict.CornerKernel.rawCheck f31244 t31244 c31244.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31244 : StrictCut c31244 := physical c31244 f31244 t31244 check31244
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30778
  · exact area30810
  · exact area30842
  · exact area30864
  · exact area31088
  · exact area31209
  · exact area31222
  · exact area31244
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0824
