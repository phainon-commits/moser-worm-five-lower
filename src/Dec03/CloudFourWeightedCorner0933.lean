import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0933
def c8784 : Cut := ⟨8784,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-6189071787913905),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8784 : AnnotatedLeaf := [⟨⟨568768387967092,[0, 6, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨20396747372128755,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨26491708915810175,[0, 9, 6, 7, 10, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨24600369362021912,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t8784 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done) .done))
def c9018 : Cut := ⟨9018,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-505242629236037)]⟩
def f9018 : AnnotatedLeaf := [⟨⟨17659176963127568,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨39005842930807438,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨8302874887587775,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7089699256405153,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t9018 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done .done) .done)) .done) .done))
def c9134 : Cut := ⟨9134,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f9134 : AnnotatedLeaf := [⟨⟨38527446622215172,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12883211825686273,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127033253563053,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12519902336463435,[0, 9, 8, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t9134 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)))
def c9135 : Cut := ⟨9135,[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f9135 : AnnotatedLeaf := [⟨⟨38527446622215172,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12883211825686273,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8127033253563053,[0, 8, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12519902336463435,[0, 9, 8, 5, 1, 7, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t9135 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (1,0) (.branch (0,1) .done (.branch (1,1) .done .done)) .done))))
def c9753 : Cut := ⟨9753,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9753 : AnnotatedLeaf := [⟨⟨197161827275919,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4928142367898214,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨22124713503268111,[6, 2, 7, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨44807576339485690,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t9753 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done))) .done)
def c9927 : Cut := ⟨9927,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-5919981710178518),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f9927 : AnnotatedLeaf := [⟨⟨2249561993044806,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13509507537968734,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3500897309630457,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52797627197283937,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t9927 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done) .done))
def c10159 : Cut := ⟨10159,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10159 : AnnotatedLeaf := [⟨⟨26654173354035008,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13544915847045437,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10729225223933524,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21129279612913965,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t10159 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) .done .done)))) .done))
def c10186 : Cut := ⟨10186,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-2719696793371279,0),(-2152720621883098,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10186 : AnnotatedLeaf := [⟨⟨37725061283091497,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4486108947940590,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7509883963316899,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22336539843578948,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t10186 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,1) (.branch (2,0) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done)) .done)
def cuts : List Cut := [c8784,c9018,c9134,c9135,c9753,c9927,c10159,c10186]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8784,t8784,c8784.box),(f9018,t9018,c9018.box),(f9134,t9134,c9134.box),(f9135,t9135,c9135.box),(f9753,t9753,c9753.box),(f9927,t9927,c9927.box),(f10159,t10159,c10159.box),(f10186,t10186,c10186.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8784 : FifthStrict.CornerKernel.rawCheck f8784 t8784 c8784.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8784 : StrictCut c8784 := physical c8784 f8784 t8784 check8784
theorem check9018 : FifthStrict.CornerKernel.rawCheck f9018 t9018 c9018.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9018 : StrictCut c9018 := physical c9018 f9018 t9018 check9018
theorem check9134 : FifthStrict.CornerKernel.rawCheck f9134 t9134 c9134.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9134 : StrictCut c9134 := physical c9134 f9134 t9134 check9134
theorem check9135 : FifthStrict.CornerKernel.rawCheck f9135 t9135 c9135.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9135 : StrictCut c9135 := physical c9135 f9135 t9135 check9135
theorem check9753 : FifthStrict.CornerKernel.rawCheck f9753 t9753 c9753.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9753 : StrictCut c9753 := physical c9753 f9753 t9753 check9753
theorem check9927 : FifthStrict.CornerKernel.rawCheck f9927 t9927 c9927.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9927 : StrictCut c9927 := physical c9927 f9927 t9927 check9927
theorem check10159 : FifthStrict.CornerKernel.rawCheck f10159 t10159 c10159.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10159 : StrictCut c10159 := physical c10159 f10159 t10159 check10159
theorem check10186 : FifthStrict.CornerKernel.rawCheck f10186 t10186 c10186.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10186 : StrictCut c10186 := physical c10186 f10186 t10186 check10186
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8784
  · exact area9018
  · exact area9134
  · exact area9135
  · exact area9753
  · exact area9927
  · exact area10159
  · exact area10186
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0933
