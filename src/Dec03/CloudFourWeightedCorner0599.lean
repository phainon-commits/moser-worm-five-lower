import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0599
def c31908 : Cut := ⟨31908,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31908 : AnnotatedLeaf := [⟨⟨3311999260296752,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12493970309084690,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7507893645494200,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6506394546460906,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42237336276591386,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t31908 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c31943 : Cut := ⟨31943,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(-2719696793371279,-1359848396685640),(-12916323731298583,-11839963420357035),(0,5087270462533355),(-4305441243766195,-2152720621883098)]⟩
def f31943 : AnnotatedLeaf := [⟨⟨5906674624021425,[6, 2, 10, 11, 0]⟩,.terminal⟩,⟨⟨12060982087730850,[6, 2, 10, 11, 12, 0]⟩,.terminal⟩,⟨⟨8623928451499289,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19369980143193038,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26096028731483332,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31943 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done)))
def c31954 : Cut := ⟨31954,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(4759469388399736,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31954 : AnnotatedLeaf := [⟨⟨14775262962990925,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1915550186724617,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22073434292880493,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13356908446242949,[6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19936438149088950,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31954 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done .done) .done))
def c31970 : Cut := ⟨31970,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31970 : AnnotatedLeaf := [⟨⟨3758979656886808,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6158433697720945,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16676452503554986,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32080777254319767,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13382950925445427,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31970 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done))
def c32164 : Cut := ⟨32164,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f32164 : AnnotatedLeaf := [⟨⟨1776720853601457,[0, 9, 5, 1, 3, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨769947642086246,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38959465981714530,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨2099466961412524,[2, 10, 1, 7, 0]⟩,.terminal⟩,⟨⟨28451992599113176,[0, 2, 1, 4]⟩,.terminal⟩]
def t32164 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def c32170 : Cut := ⟨32170,[(58951981266903670,61310060517579817),(84006573305337727,84890853024341283),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5755647881791559,-4305441243766195),(-339962099171410,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f32170 : AnnotatedLeaf := [⟨⟨11216719923642832,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14251113054822418,[2, 10, 1, 7, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14930568176242449,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9438430448276763,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22220762434943472,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t32170 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done))
def c32205 : Cut := ⟨32205,[(66026219018932111,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32205 : AnnotatedLeaf := [⟨⟨8100662263815398,[0, 9, 8, 2, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨20213309418237679,[0, 9, 5, 1, 7]⟩,.terminal⟩,⟨⟨14079595084309879,[0, 9, 8, 2, 1, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨2718497827064081,[0, 9, 8, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26945529444500896,[0, 8, 5, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t32205 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) .done .done)))
def c32380 : Cut := ⟨32380,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,14148475504056880),(-10878787173485114,-9518938776799475),(-538180155470775,0),(-10878787173485114,-9518938776799475),(0,3665680056828273),(-5439393586742557,0),(0,4305441243766194)]⟩
def f32380 : AnnotatedLeaf := [⟨⟨27023380712295637,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1855479877797986,[0, 2, 8, 5, 10, 1, 4, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19072226418942738,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18231881100714476,[0, 2, 8, 5, 3, 10, 1, 11, 4]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal (.cut 1 5 true (.side 8 true) .terminal .terminal)) .terminal))⟩,⟨⟨5874625928177097,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t32380 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)
def cuts : List Cut := [c31908,c31943,c31954,c31970,c32164,c32170,c32205,c32380]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31908,t31908,c31908.box),(f31943,t31943,c31943.box),(f31954,t31954,c31954.box),(f31970,t31970,c31970.box),(f32164,t32164,c32164.box),(f32170,t32170,c32170.box),(f32205,t32205,c32205.box),(f32380,t32380,c32380.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31908 : FifthStrict.CornerKernel.rawCheck f31908 t31908 c31908.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31908 : StrictCut c31908 := physical c31908 f31908 t31908 check31908
theorem check31943 : FifthStrict.CornerKernel.rawCheck f31943 t31943 c31943.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31943 : StrictCut c31943 := physical c31943 f31943 t31943 check31943
theorem check31954 : FifthStrict.CornerKernel.rawCheck f31954 t31954 c31954.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31954 : StrictCut c31954 := physical c31954 f31954 t31954 check31954
theorem check31970 : FifthStrict.CornerKernel.rawCheck f31970 t31970 c31970.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31970 : StrictCut c31970 := physical c31970 f31970 t31970 check31970
theorem check32164 : FifthStrict.CornerKernel.rawCheck f32164 t32164 c32164.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32164 : StrictCut c32164 := physical c32164 f32164 t32164 check32164
theorem check32170 : FifthStrict.CornerKernel.rawCheck f32170 t32170 c32170.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32170 : StrictCut c32170 := physical c32170 f32170 t32170 check32170
theorem check32205 : FifthStrict.CornerKernel.rawCheck f32205 t32205 c32205.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32205 : StrictCut c32205 := physical c32205 f32205 t32205 check32205
theorem check32380 : FifthStrict.CornerKernel.rawCheck f32380 t32380 c32380.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32380 : StrictCut c32380 := physical c32380 f32380 t32380 check32380
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31908
  · exact area31943
  · exact area31954
  · exact area31970
  · exact area32164
  · exact area32170
  · exact area32205
  · exact area32380
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0599
