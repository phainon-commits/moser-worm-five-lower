import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0172
def c1227 : Cut := ⟨1227,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(6799241983428195,8159090380113834),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]⟩
def f1227 : AnnotatedLeaf := [⟨⟨21103813062918656,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18058257898545664,[12, 0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9715609905512448,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9228384123035392,[12, 0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6714197253822720,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3342480520002560,[2, 7, 1, 3, 4, 5, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3143022468480512,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨751828805609984,[2, 1, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t1227 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done) .done)
def c2198 : Cut := ⟨2198,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f2198 : AnnotatedLeaf := [⟨⟨39267365832294912,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13834352693123328,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9378014820852736,[7, 1, 11, 8, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2543134499685120,[11, 12, 0, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2119912884054784,[1, 8, 4, 0, 9, 6, 2, 7, 10]⟩,(.cut 1 5 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1736558739634688,[2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1671100952086528,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1507153616195840,[7, 1, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t2198 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done .done))) .done)
def c2325 : Cut := ⟨2325,[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]⟩
def f2325 : AnnotatedLeaf := [⟨⟨27188011972802304,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨10804165604430848,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨411768963033856,[5, 0, 6, 2, 7, 11, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15061690263121152,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5376969172922880,[0, 2, 7, 10, 3, 4]⟩,.terminal⟩,⟨⟨4124267153867776,[0, 2, 7, 10, 11, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5366589965924864,[1, 4, 12, 0, 9, 6, 2, 7, 10, 11]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3724130941824256,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t2325 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done .done) .done)) .done)
def c22396 : Cut := ⟨22396,[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(4421398595017775,5305678314021330),(16658142859399078,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f22396 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t22396 : CornerProof.Search := (.branch (1,3) (.branch (0,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done) .done)
def c297 : Cut := ⟨297,[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4275786661515826),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f297 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 6, 1, 7, 8, 12, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t297 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done))
def c322 : Cut := ⟨322,[(58951981266903670,61310060517579817),(106113566280426603,113187804032455044),(0,3537118876014220),(-2719696793371279,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,679924198342819),(0,2152720621883097)]⟩
def f322 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t322 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done))
def c323 : Cut := ⟨323,[(0,4716158501352293),(99039328528398163,113187804032455044),(0,14148475504056880),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(990735713098159,8610882487532388),(0,2719696793371278),(-4305441243766195,0)]⟩
def f323 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t323 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (0,3) (.branch (1,3) .done .done) .done))) .done)
def c325 : Cut := ⟨325,[(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11051076160253859),(-5439393586742557,0),(12916323731298582,13454503886769356),(0,5439393586742556),(0,4305441243766194)]⟩
def f325 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t325 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (0,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done) .done) .done)
def cuts : List Cut := [c1227,c2198,c2325,c22396,c297,c322,c323,c325]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1227,t1227,c1227.box),(f2198,t2198,c2198.box),(f2325,t2325,c2325.box),(f22396,t22396,c22396.box),(f297,t297,c297.box),(f322,t322,c322.box),(f323,t323,c323.box),(f325,t325,c325.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1227 : FifthStrict.CornerKernel.rawCheck f1227 t1227 c1227.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1227 : StrictCut c1227 := physical c1227 f1227 t1227 check1227
theorem check2198 : FifthStrict.CornerKernel.rawCheck f2198 t2198 c2198.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2198 : StrictCut c2198 := physical c2198 f2198 t2198 check2198
theorem check2325 : FifthStrict.CornerKernel.rawCheck f2325 t2325 c2325.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2325 : StrictCut c2325 := physical c2325 f2325 t2325 check2325
theorem check22396 : FifthStrict.CornerKernel.rawCheck f22396 t22396 c22396.box = true := check_of_batch batchCheckOK 3 rfl
theorem area22396 : StrictCut c22396 := physical c22396 f22396 t22396 check22396
theorem check297 : FifthStrict.CornerKernel.rawCheck f297 t297 c297.box = true := check_of_batch batchCheckOK 4 rfl
theorem area297 : StrictCut c297 := physical c297 f297 t297 check297
theorem check322 : FifthStrict.CornerKernel.rawCheck f322 t322 c322.box = true := check_of_batch batchCheckOK 5 rfl
theorem area322 : StrictCut c322 := physical c322 f322 t322 check322
theorem check323 : FifthStrict.CornerKernel.rawCheck f323 t323 c323.box = true := check_of_batch batchCheckOK 6 rfl
theorem area323 : StrictCut c323 := physical c323 f323 t323 check323
theorem check325 : FifthStrict.CornerKernel.rawCheck f325 t325 c325.box = true := check_of_batch batchCheckOK 7 rfl
theorem area325 : StrictCut c325 := physical c325 f325 t325 check325
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1227
  · exact area2198
  · exact area2325
  · exact area22396
  · exact area297
  · exact area322
  · exact area323
  · exact area325
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0172
