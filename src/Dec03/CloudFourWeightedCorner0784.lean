import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0784
def c12742 : Cut := ⟨12742,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f12742 : AnnotatedLeaf := [⟨⟨7320588368039002,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨5540950334800513,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1503328649271629,[2, 7, 1, 8, 5, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7639325047202611,[4, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41490838091339863,[2, 7, 1, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7781549227838129,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨781014319436185,[0, 6, 2, 1, 12]⟩,.terminal⟩]
def t12742 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (2,0) .done .done))))
def c12860 : Cut := ⟨12860,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12860 : AnnotatedLeaf := [⟨⟨248380509036104,[0, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨1088198220720475,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2101142084301124,[9, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨52686913730463611,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨3279481328744098,[0, 6, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2114023460099314,[6, 2, 7, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨10539454704563207,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩]
def t12860 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))))
def c13419 : Cut := ⟨13419,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13419 : AnnotatedLeaf := [⟨⟨3569832504003534,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22527775487672298,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5300516409292505,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨1031113113859718,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4623113416093080,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13375180941697366,[2, 7, 10, 1, 3, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨21630062165309431,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13419 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done))
def c15427 : Cut := ⟨15427,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f15427 : AnnotatedLeaf := [⟨⟨13839351909092641,[6, 2, 10, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨4917869116705954,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1810911463207425,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25123076327217622,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12205032640288904,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1532768069078969,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12628584512336417,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t15427 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (0,3) .done .done) .done) .done))
def c15705 : Cut := ⟨15705,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15705 : AnnotatedLeaf := [⟨⟨7175270617951518,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1380495456802589,[9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2638001859056749,[9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12514484050251831,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨40168536028743365,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4400532484484442,[9, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨3780273540637438,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t15705 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))
def c15847 : Cut := ⟨15847,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,0),(-10878787173485114,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]⟩
def f15847 : AnnotatedLeaf := [⟨⟨16664306386769907,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨966006555630659,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7519180394244224,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7431127815769727,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18319917952401591,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1435519498920584,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19721535434191241,[0, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15847 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done)
def c15864 : Cut := ⟨15864,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2728469445157425),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15864 : AnnotatedLeaf := [⟨⟨4841879834404785,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18213402903084482,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨2514226146724969,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19791272465679499,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16903397430052026,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨4451743591542139,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5341671666440032,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15864 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done)
def c15885 : Cut := ⟨15885,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]⟩
def f15885 : AnnotatedLeaf := [⟨⟨12908760985665164,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨4737128413019908,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6811442300064894,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10686780480112236,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15157866131314665,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19924029719477557,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1831586008273507,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t15885 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done)
def cuts : List Cut := [c12742,c12860,c13419,c15427,c15705,c15847,c15864,c15885]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12742,t12742,c12742.box),(f12860,t12860,c12860.box),(f13419,t13419,c13419.box),(f15427,t15427,c15427.box),(f15705,t15705,c15705.box),(f15847,t15847,c15847.box),(f15864,t15864,c15864.box),(f15885,t15885,c15885.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12742 : FifthStrict.CornerKernel.rawCheck f12742 t12742 c12742.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12742 : StrictCut c12742 := physical c12742 f12742 t12742 check12742
theorem check12860 : FifthStrict.CornerKernel.rawCheck f12860 t12860 c12860.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12860 : StrictCut c12860 := physical c12860 f12860 t12860 check12860
theorem check13419 : FifthStrict.CornerKernel.rawCheck f13419 t13419 c13419.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13419 : StrictCut c13419 := physical c13419 f13419 t13419 check13419
theorem check15427 : FifthStrict.CornerKernel.rawCheck f15427 t15427 c15427.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15427 : StrictCut c15427 := physical c15427 f15427 t15427 check15427
theorem check15705 : FifthStrict.CornerKernel.rawCheck f15705 t15705 c15705.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15705 : StrictCut c15705 := physical c15705 f15705 t15705 check15705
theorem check15847 : FifthStrict.CornerKernel.rawCheck f15847 t15847 c15847.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15847 : StrictCut c15847 := physical c15847 f15847 t15847 check15847
theorem check15864 : FifthStrict.CornerKernel.rawCheck f15864 t15864 c15864.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15864 : StrictCut c15864 := physical c15864 f15864 t15864 check15864
theorem check15885 : FifthStrict.CornerKernel.rawCheck f15885 t15885 c15885.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15885 : StrictCut c15885 := physical c15885 f15885 t15885 check15885
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12742
  · exact area12860
  · exact area13419
  · exact area15427
  · exact area15705
  · exact area15847
  · exact area15864
  · exact area15885
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0784
