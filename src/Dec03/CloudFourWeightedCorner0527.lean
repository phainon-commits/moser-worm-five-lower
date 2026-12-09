import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0527
def c13080 : Cut := ⟨13080,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16369454782417238),(5919981710178516,6458161865649291),(-21753364021750591,-16318180760227671),(5415309056511319,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f13080 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13080 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c13084 : Cut := ⟨13084,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(4744769188856037,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f13084 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13084 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c13086 : Cut := ⟨13086,[(16506554754733027,17685594380071100),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(5077261662721486,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]⟩
def f13086 : AnnotatedLeaf := [⟨⟨21927982414361799,[0, 2, 6, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨21474854431207377,[9, 5, 6, 1, 11, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13309809283579841,[8, 9, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15344947908778917,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t13086 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)
def c13088 : Cut := ⟨13088,[(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13088 : AnnotatedLeaf := [⟨⟨7319596559995067,[4, 0, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨19956893026357572,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨13909886249900963,[8, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨30871218201674332,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t13088 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def c13126 : Cut := ⟨13126,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f13126 : AnnotatedLeaf := [⟨⟨14706053502639677,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23219783690492082,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4489799661363510,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29641957183432665,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t13126 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (2,1) .done .done) .done))
def c13276 : Cut := ⟨13276,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7842198015069627,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13276 : AnnotatedLeaf := [⟨⟨72508458403823,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24798728137795233,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46642948354889148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨543409086839730,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t13276 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c13277 : Cut := ⟨13277,[(56593902016227524,61310060517579817),(206921454246831877,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7793690283915175,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6633647327289559),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f13277 : AnnotatedLeaf := [⟨⟨72508458403823,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24798728137795233,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46642948354889148,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨543409086839730,[0, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t13277 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c13391 : Cut := ⟨13391,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12181187112892060),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f13391 : AnnotatedLeaf := [⟨⟨10845113867157655,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42416960912785717,[9, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13739981158425661,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5055538099558902,[5, 0, 2, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t13391 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c13080,c13084,c13086,c13088,c13126,c13276,c13277,c13391]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13080,t13080,c13080.box),(f13084,t13084,c13084.box),(f13086,t13086,c13086.box),(f13088,t13088,c13088.box),(f13126,t13126,c13126.box),(f13276,t13276,c13276.box),(f13277,t13277,c13277.box),(f13391,t13391,c13391.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13080 : FifthStrict.CornerKernel.rawCheck f13080 t13080 c13080.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13080 : StrictCut c13080 := physical c13080 f13080 t13080 check13080
theorem check13084 : FifthStrict.CornerKernel.rawCheck f13084 t13084 c13084.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13084 : StrictCut c13084 := physical c13084 f13084 t13084 check13084
theorem check13086 : FifthStrict.CornerKernel.rawCheck f13086 t13086 c13086.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13086 : StrictCut c13086 := physical c13086 f13086 t13086 check13086
theorem check13088 : FifthStrict.CornerKernel.rawCheck f13088 t13088 c13088.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13088 : StrictCut c13088 := physical c13088 f13088 t13088 check13088
theorem check13126 : FifthStrict.CornerKernel.rawCheck f13126 t13126 c13126.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13126 : StrictCut c13126 := physical c13126 f13126 t13126 check13126
theorem check13276 : FifthStrict.CornerKernel.rawCheck f13276 t13276 c13276.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13276 : StrictCut c13276 := physical c13276 f13276 t13276 check13276
theorem check13277 : FifthStrict.CornerKernel.rawCheck f13277 t13277 c13277.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13277 : StrictCut c13277 := physical c13277 f13277 t13277 check13277
theorem check13391 : FifthStrict.CornerKernel.rawCheck f13391 t13391 c13391.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13391 : StrictCut c13391 := physical c13391 f13391 t13391 check13391
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13080
  · exact area13084
  · exact area13086
  · exact area13088
  · exact area13126
  · exact area13276
  · exact area13277
  · exact area13391
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0527
