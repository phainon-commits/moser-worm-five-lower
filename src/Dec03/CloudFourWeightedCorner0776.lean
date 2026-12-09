import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0776
def c26633 : Cut := ⟨26633,[(60131020892241743,61310060517579817),(328952055469322472,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f26633 : AnnotatedLeaf := [⟨⟨21499969889436514,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18955595851658166,[2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3080173986802861,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2177502957854997,[5, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22271759972144717,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4072591380030678,[4, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26633 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c26650 : Cut := ⟨26650,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26650 : AnnotatedLeaf := [⟨⟨11106363419037005,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10437280916890222,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29446491850901445,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨2586289361183169,[0, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7814410076978400,[0, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10666758412937692,[2, 1, 5, 12, 9]⟩,.terminal⟩]
def t26650 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))
def c26822 : Cut := ⟨26822,[(61310060517579817,66026219018932111),(334257733783343802,335142013502347357),(3537118876014220,7074237752028440),(4759469388399736,5099431487571146),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26822 : AnnotatedLeaf := [⟨⟨4160596328435516,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5968894621184244,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24621710443475343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20124904478128337,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8615325198492796,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8566162968211697,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26822 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))))
def c26875 : Cut := ⟨26875,[(63668139768255964,64847179393594037),(311266461089251372,321877817717294032),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-11649675887749496,-8885182689604687),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26875 : AnnotatedLeaf := [⟨⟨11515391589285827,[0, 6, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2916848100041306,[0, 9, 6, 2, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨16321718067518991,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12855774599719640,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19782160154186329,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8665701527175840,[2, 10, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t26875 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))
def c26966 : Cut := ⟨26966,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26966 : AnnotatedLeaf := [⟨⟨10844367710771392,[0, 9, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20639992984956123,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2841824038972024,[7, 10, 1, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12222116474823948,[7, 10, 11, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨4466398669469317,[7, 2, 10, 11, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨21042894158935130,[0, 9, 6, 7, 8, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t26966 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done)
def c27197 : Cut := ⟨27197,[(68384298269608258,69563337894946331),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27197 : AnnotatedLeaf := [⟨⟨15254254434737184,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9810022751571501,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7486240281422342,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2873390456180798,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17229292128567270,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19404393985448838,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t27197 : CornerProof.Search := (.branch (0,0) (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)
def c27684 : Cut := ⟨27684,[(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(7074237752028440,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-5439393586742557,0),(-8289140286121458,0)]⟩
def f27684 : AnnotatedLeaf := [⟨⟨1918313523401141,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4375587010094694,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨17071404644442652,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨13689802209182489,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26350282367033345,[0, 9, 8, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8652204283773612,[0, 2, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t27684 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done)))
def c27856 : Cut := ⟨27856,[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,4421398595017775),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f27856 : AnnotatedLeaf := [⟨⟨1903004527244504,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3737077246753919,[8, 1, 6, 12, 0]⟩,.terminal⟩,⟨⟨12475808145419614,[0, 7, 8, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨20608611563073246,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨17564459885061734,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15768632670374916,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27856 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))))
def cuts : List Cut := [c26633,c26650,c26822,c26875,c26966,c27197,c27684,c27856]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26633,t26633,c26633.box),(f26650,t26650,c26650.box),(f26822,t26822,c26822.box),(f26875,t26875,c26875.box),(f26966,t26966,c26966.box),(f27197,t27197,c27197.box),(f27684,t27684,c27684.box),(f27856,t27856,c27856.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26633 : FifthStrict.CornerKernel.rawCheck f26633 t26633 c26633.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26633 : StrictCut c26633 := physical c26633 f26633 t26633 check26633
theorem check26650 : FifthStrict.CornerKernel.rawCheck f26650 t26650 c26650.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26650 : StrictCut c26650 := physical c26650 f26650 t26650 check26650
theorem check26822 : FifthStrict.CornerKernel.rawCheck f26822 t26822 c26822.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26822 : StrictCut c26822 := physical c26822 f26822 t26822 check26822
theorem check26875 : FifthStrict.CornerKernel.rawCheck f26875 t26875 c26875.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26875 : StrictCut c26875 := physical c26875 f26875 t26875 check26875
theorem check26966 : FifthStrict.CornerKernel.rawCheck f26966 t26966 c26966.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26966 : StrictCut c26966 := physical c26966 f26966 t26966 check26966
theorem check27197 : FifthStrict.CornerKernel.rawCheck f27197 t27197 c27197.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27197 : StrictCut c27197 := physical c27197 f27197 t27197 check27197
theorem check27684 : FifthStrict.CornerKernel.rawCheck f27684 t27684 c27684.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27684 : StrictCut c27684 := physical c27684 f27684 t27684 check27684
theorem check27856 : FifthStrict.CornerKernel.rawCheck f27856 t27856 c27856.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27856 : StrictCut c27856 := physical c27856 f27856 t27856 check27856
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26633
  · exact area26650
  · exact area26822
  · exact area26875
  · exact area26966
  · exact area27197
  · exact area27684
  · exact area27856
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0776
