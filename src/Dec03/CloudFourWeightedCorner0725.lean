import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0725
def c31441 : Cut := ⟨31441,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4574531321501583),(0,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31441 : AnnotatedLeaf := [⟨⟨19864861087209223,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3396814078210342,[2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29817668113284677,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18978250759223691,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31441 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def c31912 : Cut := ⟨31912,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31912 : AnnotatedLeaf := [⟨⟨24566804430315887,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6501439296340500,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24441548299866825,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16547802011404722,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31912 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c31968 : Cut := ⟨31968,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31968 : AnnotatedLeaf := [⟨⟨7902472543060163,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41334968261341162,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12375886239955268,[2, 7, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨10444266993571341,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31968 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))))
def c32181 : Cut := ⟨32181,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,5439393586742556),(-2152720621883098,0)]⟩
def f32181 : AnnotatedLeaf := [⟨⟨2963618447582291,[0, 2, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩,⟨⟨19465612925551950,[0, 9, 2, 5, 10, 1, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨34679283988455889,[0, 2, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14949078676337804,[0, 9, 5, 10, 11, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32181 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c32289 : Cut := ⟨32289,[(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f32289 : AnnotatedLeaf := [⟨⟨26489808370277617,[2, 1, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30281863392025522,[0, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6613114509255336,[0, 8, 2, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8672807766369459,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩]
def t32289 : CornerProof.Search := (.branch (0,3) (.branch (2,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
def c32528 : Cut := ⟨32528,[(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(3537118876014220,14148475504056880),(0,2719696793371278),(3229080932824645,4305441243766194),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]⟩
def f32528 : AnnotatedLeaf := [⟨⟨20376720116787417,[0, 8, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19508424667478505,[0, 9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9525739752668758,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22646709500993253,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32528 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (2,3) .done .done)) .done))
def c32672 : Cut := ⟨32672,[(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,12322799020151038),(10878787173485113,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f32672 : AnnotatedLeaf := [⟨⟨17090453340585550,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10221043077206303,[0, 8, 10, 11, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23657657080988676,[0, 8, 10, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21088440539147405,[0, 8, 3, 6, 4]⟩,.terminal⟩]
def t32672 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)
def c32842 : Cut := ⟨32842,[(60131020892241743,61310060517579817),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32842 : AnnotatedLeaf := [⟨⟨28406118068617652,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨4415712565189504,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4137802349713498,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨35097961054407281,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32842 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)
def cuts : List Cut := [c31441,c31912,c31968,c32181,c32289,c32528,c32672,c32842]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31441,t31441,c31441.box),(f31912,t31912,c31912.box),(f31968,t31968,c31968.box),(f32181,t32181,c32181.box),(f32289,t32289,c32289.box),(f32528,t32528,c32528.box),(f32672,t32672,c32672.box),(f32842,t32842,c32842.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31441 : FifthStrict.CornerKernel.rawCheck f31441 t31441 c31441.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31441 : StrictCut c31441 := physical c31441 f31441 t31441 check31441
theorem check31912 : FifthStrict.CornerKernel.rawCheck f31912 t31912 c31912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31912 : StrictCut c31912 := physical c31912 f31912 t31912 check31912
theorem check31968 : FifthStrict.CornerKernel.rawCheck f31968 t31968 c31968.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31968 : StrictCut c31968 := physical c31968 f31968 t31968 check31968
theorem check32181 : FifthStrict.CornerKernel.rawCheck f32181 t32181 c32181.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32181 : StrictCut c32181 := physical c32181 f32181 t32181 check32181
theorem check32289 : FifthStrict.CornerKernel.rawCheck f32289 t32289 c32289.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32289 : StrictCut c32289 := physical c32289 f32289 t32289 check32289
theorem check32528 : FifthStrict.CornerKernel.rawCheck f32528 t32528 c32528.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32528 : StrictCut c32528 := physical c32528 f32528 t32528 check32528
theorem check32672 : FifthStrict.CornerKernel.rawCheck f32672 t32672 c32672.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32672 : StrictCut c32672 := physical c32672 f32672 t32672 check32672
theorem check32842 : FifthStrict.CornerKernel.rawCheck f32842 t32842 c32842.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32842 : StrictCut c32842 := physical c32842 f32842 t32842 check32842
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31441
  · exact area31912
  · exact area31968
  · exact area32181
  · exact area32289
  · exact area32528
  · exact area32672
  · exact area32842
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0725
