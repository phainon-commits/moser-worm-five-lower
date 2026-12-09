import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0957
def c28289 : Cut := ⟨28289,[(14148475504056880,16506554754733027),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,4305441243766194)]⟩
def f28289 : AnnotatedLeaf := [⟨⟨12665889580832397,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11247443336185565,[0, 9, 7, 8, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5270005206364214,[0, 9, 2, 10, 1, 5, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29118359539440128,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13755896375105630,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t28289 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)) .done)
def c28315 : Cut := ⟨28315,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12698990101344848,-10763603109415486),(4079545190056917,5439393586742556),(-1076360310941549,-807270233206162)]⟩
def f28315 : AnnotatedLeaf := [⟨⟨5985479108797637,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨11781369571592310,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨25477729872833578,[0, 6, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨18874748600241898,[0, 2, 8, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9938266884462510,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t28315 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) (.branch (2,3) .done .done) .done) .done)) .done))
def c28664 : Cut := ⟨28664,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28664 : AnnotatedLeaf := [⟨⟨11190715141778793,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4562353808844307,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7612826883414306,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2470189666322580,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨46221508537567947,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t28664 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (2,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)) .done)
def c28836 : Cut := ⟨28836,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(0,14148475504056880),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28836 : AnnotatedLeaf := [⟨⟨4535157250679406,[0, 9, 2, 7, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19035540797881892,[0, 9, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25605716337578330,[0, 6, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14814955369488296,[0, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8066224282300010,[0, 6, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28836 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)) .done))
def c28856 : Cut := ⟨28856,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-9687242798473938),(13598483966856391,14958332363542030),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28856 : AnnotatedLeaf := [⟨⟨2869030032119390,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18054964989370298,[2, 7, 3, 1, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨3968477235902721,[0, 6, 2, 7, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22638107049244224,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24527014731291301,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28856 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))))
def c29078 : Cut := ⟨29078,[(61310060517579817,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]⟩
def f29078 : AnnotatedLeaf := [⟨⟨21987561434552209,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11058911703029542,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨2220294576247203,[0, 8, 5, 3, 4]⟩,.terminal⟩,⟨⟨8607187590282905,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨28183638733816075,[0, 8, 5, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t29078 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done) .done)))
def c29104 : Cut := ⟨29104,[(66026219018932111,70742377520284405),(99039328528398163,106113566280426603),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f29104 : AnnotatedLeaf := [⟨⟨29258012633062780,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13252198732743360,[0, 8, 5, 10, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3227523191756733,[0, 8, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18434884546652413,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨7884974933712648,[0, 8, 5, 10, 11, 7]⟩,(.rotate 1 .terminal)⟩]
def t29104 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,3) (.branch (0,3) .done .done) (.branch (0,3) .done .done)) .done) .done))
def c29411 : Cut := ⟨29411,[(58951981266903670,61310060517579817),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29411 : AnnotatedLeaf := [⟨⟨9275902229805305,[0, 2, 10, 11, 5, 4]⟩,.terminal⟩,⟨⟨3209608085402227,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨5261427248935729,[0, 9, 7, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2333220569159243,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51977435904625429,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29411 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done)))
def cuts : List Cut := [c28289,c28315,c28664,c28836,c28856,c29078,c29104,c29411]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28289,t28289,c28289.box),(f28315,t28315,c28315.box),(f28664,t28664,c28664.box),(f28836,t28836,c28836.box),(f28856,t28856,c28856.box),(f29078,t29078,c29078.box),(f29104,t29104,c29104.box),(f29411,t29411,c29411.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28289 : FifthStrict.CornerKernel.rawCheck f28289 t28289 c28289.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28289 : StrictCut c28289 := physical c28289 f28289 t28289 check28289
theorem check28315 : FifthStrict.CornerKernel.rawCheck f28315 t28315 c28315.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28315 : StrictCut c28315 := physical c28315 f28315 t28315 check28315
theorem check28664 : FifthStrict.CornerKernel.rawCheck f28664 t28664 c28664.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28664 : StrictCut c28664 := physical c28664 f28664 t28664 check28664
theorem check28836 : FifthStrict.CornerKernel.rawCheck f28836 t28836 c28836.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28836 : StrictCut c28836 := physical c28836 f28836 t28836 check28836
theorem check28856 : FifthStrict.CornerKernel.rawCheck f28856 t28856 c28856.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28856 : StrictCut c28856 := physical c28856 f28856 t28856 check28856
theorem check29078 : FifthStrict.CornerKernel.rawCheck f29078 t29078 c29078.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29078 : StrictCut c29078 := physical c29078 f29078 t29078 check29078
theorem check29104 : FifthStrict.CornerKernel.rawCheck f29104 t29104 c29104.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29104 : StrictCut c29104 := physical c29104 f29104 t29104 check29104
theorem check29411 : FifthStrict.CornerKernel.rawCheck f29411 t29411 c29411.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29411 : StrictCut c29411 := physical c29411 f29411 t29411 check29411
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28289
  · exact area28315
  · exact area28664
  · exact area28836
  · exact area28856
  · exact area29078
  · exact area29104
  · exact area29411
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0957
