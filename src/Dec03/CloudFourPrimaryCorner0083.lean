import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0083
def c1104 : Cut := ⟨1104,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(6799241983428195,7139204082599604),(-4305441243766195,-4036351166030808),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-169981049585705,0),(-2152720621883098,-1076360310941549)]⟩
def f1104 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t1104 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done .done)))
def c1111 : Cut := ⟨1111,[(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-4170896204898502),(-2719696793371279,-1359848396685640),(-5516346593575438,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f1111 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t1111 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)
def c1122 : Cut := ⟨1122,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,7129406456574265),(-2719696793371279,0),(0,4305441243766194)]⟩
def f1122 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 5, 6]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩]
def t1122 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)
def c1128 : Cut := ⟨1128,[(58951981266903670,61310060517579817),(332931314204838469,333373454064340247),(3537118876014220,7074237752028440),(5099431487571146,5439393586742556),(-4574531321501583,-4439986282633889),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1128 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t1128 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (0,3) .done .done)))
def c1131 : Cut := ⟨1131,[(58951981266903670,61310060517579817),(336026293221350912,336910572940354467),(0,3537118876014220),(2719696793371278,5439393586742556),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1131 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t1131 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c1138 : Cut := ⟨1138,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4419507289228326),(-3767261088295421,-3632716049427728),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1138 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t1138 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c1142 : Cut := ⟨1142,[(61310060517579817,63668139768255964),(334699873642845579,335142013502347357),(3537118876014220,7074237752028440),(0,1359848396685639),(-5112711476972357,-4843621399236970),(-5439393586742557,-2719696793371279),(-5381801554707744,-5112711476972357),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1142 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t1142 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)
def c1160 : Cut := ⟨1160,[(61310060517579817,63668139768255964),(335142013502347357,336026293221350912),(0,3537118876014220),(3399620991714097,4079545190056917),(-5381801554707744,-4305441243766195),(0,339962099171409),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f1160 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1160 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done .done)))
def cuts : List Cut := [c1104,c1111,c1122,c1128,c1131,c1138,c1142,c1160]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1104,t1104,c1104.box),(f1111,t1111,c1111.box),(f1122,t1122,c1122.box),(f1128,t1128,c1128.box),(f1131,t1131,c1131.box),(f1138,t1138,c1138.box),(f1142,t1142,c1142.box),(f1160,t1160,c1160.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1104 : FifthStrict.CornerKernel.rawCheck f1104 t1104 c1104.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1104 : StrictCut c1104 := physical c1104 f1104 t1104 check1104
theorem check1111 : FifthStrict.CornerKernel.rawCheck f1111 t1111 c1111.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1111 : StrictCut c1111 := physical c1111 f1111 t1111 check1111
theorem check1122 : FifthStrict.CornerKernel.rawCheck f1122 t1122 c1122.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1122 : StrictCut c1122 := physical c1122 f1122 t1122 check1122
theorem check1128 : FifthStrict.CornerKernel.rawCheck f1128 t1128 c1128.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1128 : StrictCut c1128 := physical c1128 f1128 t1128 check1128
theorem check1131 : FifthStrict.CornerKernel.rawCheck f1131 t1131 c1131.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1131 : StrictCut c1131 := physical c1131 f1131 t1131 check1131
theorem check1138 : FifthStrict.CornerKernel.rawCheck f1138 t1138 c1138.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1138 : StrictCut c1138 := physical c1138 f1138 t1138 check1138
theorem check1142 : FifthStrict.CornerKernel.rawCheck f1142 t1142 c1142.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1142 : StrictCut c1142 := physical c1142 f1142 t1142 check1142
theorem check1160 : FifthStrict.CornerKernel.rawCheck f1160 t1160 c1160.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1160 : StrictCut c1160 := physical c1160 f1160 t1160 check1160
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1104
  · exact area1111
  · exact area1122
  · exact area1128
  · exact area1131
  · exact area1138
  · exact area1142
  · exact area1160
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0083
