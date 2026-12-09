import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0120
def c1172 : Cut := ⟨1172,[(0,9432317002704587),(254672559073023850,261746796825052290),(3537118876014220,7074237752028440),(0,2719696793371278),(0,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(1076360310941548,2152720621883097)]⟩
def f1172 : AnnotatedLeaf := [⟨⟨35007962604237824,[1, 5, 6, 12, 0, 9, 7, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24755015409045504,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9660814839659264,[1, 5, 6, 12, 0, 9, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1692431150745856,[7, 10, 1, 5, 4, 6, 12, 0]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨941370034239488,[1, 4, 12, 0, 9, 2, 3]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t1172 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
def c1173 : Cut := ⟨1173,[(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(5305678314021330,5747818173523107),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2209753644614163,2379734694199868),(-2152720621883098,-1076360310941549)]⟩
def f1173 : AnnotatedLeaf := [⟨⟨25793242710998272,[12, 0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22817561868155904,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9952491777417984,[5, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9855648264361728,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3638649416994048,[5, 12, 0, 9, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t1173 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)
def c1389 : Cut := ⟨1389,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-9518938776799475,-9178976677628066),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f1389 : AnnotatedLeaf := [⟨⟨13493290648713216,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22147296762627328,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨4388896618588160,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨19441957666103040,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12586152341896192,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t1389 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c1495 : Cut := ⟨1495,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8392238850519044,-6458161865649292),(-18357953355256130,-17678029156913310),(-9149062643003164,-8879972565267777),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f1495 : AnnotatedLeaf := [⟨⟨13937046496791808,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11546106620780544,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12830254269671936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32053765864249856,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1690420786433792,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1495 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c1496 : Cut := ⟨1496,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-7953297134133245,-6458161865649292),(-18357953355256130,-17678029156913310),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]⟩
def f1496 : AnnotatedLeaf := [⟨⟨13937046496791808,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11546106620780544,[2, 1, 5, 4, 0, 6]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12830254269671936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32053765864249856,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1690420786433792,[4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t1496 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c1986 : Cut := ⟨1986,[(71331897332953441,71626657239287959),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f1986 : AnnotatedLeaf := [⟨⟨41541053565595136,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14783403371973888,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7333930185071616,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨8190262417628672,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨208944497658624,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t1986 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def c2002 : Cut := ⟨2002,[(71921417145622478,73100456770960552),(345311230270888240,345753370130390018),(5305678314021330,6189958033024885),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f2002 : AnnotatedLeaf := [⟨⟨35195886880152320,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14129789442141952,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨12405314715691776,[7, 1, 11, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5521278110056704,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨4805324889885184,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t2002 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (1,1) .done .done)))
def c2024 : Cut := ⟨2024,[(72510936958291515,73100456770960552),(346637649849393573,346858719779144461),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2024 : AnnotatedLeaf := [⟨⟨47159588034156800,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9369345710763008,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5569572406618368,[12, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5893686029893376,[6, 2, 7, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4065401856496384,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2024 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c1172,c1173,c1389,c1495,c1496,c1986,c2002,c2024]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1172,t1172,c1172.box),(f1173,t1173,c1173.box),(f1389,t1389,c1389.box),(f1495,t1495,c1495.box),(f1496,t1496,c1496.box),(f1986,t1986,c1986.box),(f2002,t2002,c2002.box),(f2024,t2024,c2024.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1172 : FifthStrict.CornerKernel.rawCheck f1172 t1172 c1172.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1172 : StrictCut c1172 := physical c1172 f1172 t1172 check1172
theorem check1173 : FifthStrict.CornerKernel.rawCheck f1173 t1173 c1173.box = true := check_of_batch batchCheckOK 1 rfl
theorem area1173 : StrictCut c1173 := physical c1173 f1173 t1173 check1173
theorem check1389 : FifthStrict.CornerKernel.rawCheck f1389 t1389 c1389.box = true := check_of_batch batchCheckOK 2 rfl
theorem area1389 : StrictCut c1389 := physical c1389 f1389 t1389 check1389
theorem check1495 : FifthStrict.CornerKernel.rawCheck f1495 t1495 c1495.box = true := check_of_batch batchCheckOK 3 rfl
theorem area1495 : StrictCut c1495 := physical c1495 f1495 t1495 check1495
theorem check1496 : FifthStrict.CornerKernel.rawCheck f1496 t1496 c1496.box = true := check_of_batch batchCheckOK 4 rfl
theorem area1496 : StrictCut c1496 := physical c1496 f1496 t1496 check1496
theorem check1986 : FifthStrict.CornerKernel.rawCheck f1986 t1986 c1986.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1986 : StrictCut c1986 := physical c1986 f1986 t1986 check1986
theorem check2002 : FifthStrict.CornerKernel.rawCheck f2002 t2002 c2002.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2002 : StrictCut c2002 := physical c2002 f2002 t2002 check2002
theorem check2024 : FifthStrict.CornerKernel.rawCheck f2024 t2024 c2024.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2024 : StrictCut c2024 := physical c2024 f2024 t2024 check2024
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1172
  · exact area1173
  · exact area1389
  · exact area1495
  · exact area1496
  · exact area1986
  · exact area2002
  · exact area2024
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0120
