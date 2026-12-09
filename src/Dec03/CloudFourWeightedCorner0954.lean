import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0954
def c21224 : Cut := ⟨21224,[(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,10611356628042660),(-10198862975142295,-9518938776799475),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(145055539678050,4305441243766194)]⟩
def f21224 : AnnotatedLeaf := [⟨⟨10025497223756938,[7, 0, 8, 5, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7408035814246804,[9, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5219808378367727,[9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9188218676733997,[9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨40216033944822468,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21224 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done)) .done) .done))
def c21241 : Cut := ⟨21241,[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(9687242798473936,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f21241 : AnnotatedLeaf := [⟨⟨8591067361156831,[4, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26555342734376945,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2273535264077313,[0, 2, 3, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨20246670190533125,[4, 0, 2, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14390978487783721,[9, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t21241 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,3) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))) .done)
def c21384 : Cut := ⟨21384,[(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]⟩
def f21384 : AnnotatedLeaf := [⟨⟨20493102478152793,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨8240106526290421,[0, 7, 8, 10, 3, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33573986645890699,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨9633981057918851,[0, 7, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116417329675169,[0, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t21384 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))) .done) .done)
def c21523 : Cut := ⟨21523,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-6799241983428197),(-4305441243766195,0),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f21523 : AnnotatedLeaf := [⟨⟨10202955622499422,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17935918944426532,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2367287458765845,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28368652759772601,[2, 7, 10, 1, 11, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13182779252463534,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩]
def t21523 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))) .done)
def c21669 : Cut := ⟨21669,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21669 : AnnotatedLeaf := [⟨⟨4162873636637490,[0, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨41291075057173930,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2810662444199946,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20588478290402467,[0, 9, 2, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3204504609514099,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t21669 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) (.branch (1,3) .done .done) (.branch (2,0) .done .done)) .done) .done))
def c21714 : Cut := ⟨21714,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21714 : AnnotatedLeaf := [⟨⟨8597483738209005,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14351852093303233,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28281904971842290,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1271125718615386,[0, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19555227515958020,[0, 2, 1, 4, 5]⟩,.terminal⟩]
def t21714 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done))))
def c21724 : Cut := ⟨21724,[(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(0,7074237752028440),(5439393586742556,10878787173485113),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21724 : AnnotatedLeaf := [⟨⟨15410473466506833,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7900767140178827,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20585749664903284,[2, 1, 4, 5, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22462241605448352,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5698362160890638,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t21724 : CornerProof.Search := (.branch (1,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) .done .done)))) .done) .done)
def c21739 : Cut := ⟨21739,[(63668139768255964,66026219018932111),(311266461089251372,328952055469322472),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12062562298707121,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f21739 : AnnotatedLeaf := [⟨⟨4936765279075809,[0, 6, 7, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7693213463019063,[0, 6, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18022765188783321,[0, 9, 2, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27099978051849761,[0, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14304872055199979,[0, 2, 1, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t21739 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))) .done)
def cuts : List Cut := [c21224,c21241,c21384,c21523,c21669,c21714,c21724,c21739]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21224,t21224,c21224.box),(f21241,t21241,c21241.box),(f21384,t21384,c21384.box),(f21523,t21523,c21523.box),(f21669,t21669,c21669.box),(f21714,t21714,c21714.box),(f21724,t21724,c21724.box),(f21739,t21739,c21739.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21224 : FifthStrict.CornerKernel.rawCheck f21224 t21224 c21224.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21224 : StrictCut c21224 := physical c21224 f21224 t21224 check21224
theorem check21241 : FifthStrict.CornerKernel.rawCheck f21241 t21241 c21241.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21241 : StrictCut c21241 := physical c21241 f21241 t21241 check21241
theorem check21384 : FifthStrict.CornerKernel.rawCheck f21384 t21384 c21384.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21384 : StrictCut c21384 := physical c21384 f21384 t21384 check21384
theorem check21523 : FifthStrict.CornerKernel.rawCheck f21523 t21523 c21523.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21523 : StrictCut c21523 := physical c21523 f21523 t21523 check21523
theorem check21669 : FifthStrict.CornerKernel.rawCheck f21669 t21669 c21669.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21669 : StrictCut c21669 := physical c21669 f21669 t21669 check21669
theorem check21714 : FifthStrict.CornerKernel.rawCheck f21714 t21714 c21714.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21714 : StrictCut c21714 := physical c21714 f21714 t21714 check21714
theorem check21724 : FifthStrict.CornerKernel.rawCheck f21724 t21724 c21724.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21724 : StrictCut c21724 := physical c21724 f21724 t21724 check21724
theorem check21739 : FifthStrict.CornerKernel.rawCheck f21739 t21739 c21739.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21739 : StrictCut c21739 := physical c21739 f21739 t21739 check21739
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21224
  · exact area21241
  · exact area21384
  · exact area21523
  · exact area21669
  · exact area21714
  · exact area21724
  · exact area21739
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0954
