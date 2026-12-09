import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0410
def c6015 : Cut := ⟨6015,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6015 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6015 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c6168 : Cut := ⟨6168,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6168 : AnnotatedLeaf := [⟨⟨10510878258545712,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14926646600728770,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9050852402778367,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨390757668334523,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6522654715872584,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30655804391667978,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6168 : CornerProof.Search := (.branch (1,1) (.branch (1,3) .done .done) .done)
def c6290 : Cut := ⟨6290,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6290 : AnnotatedLeaf := [⟨⟨16281270915006404,[9, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨7036393865671761,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6799884701138217,[9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8337682893151424,[0, 7, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10136854443096902,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23465507219863226,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6290 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c6328 : Cut := ⟨6328,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f6328 : AnnotatedLeaf := [⟨⟨761217504280581,[0, 6, 2, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5715514828331382,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9889065671023037,[0, 9, 6, 2, 10, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨16544202158121775,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3448243168342280,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35699350707828878,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 5 true) .terminal .terminal) .terminal))⟩]
def t6328 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done .done) .done)
def c6401 : Cut := ⟨6401,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6401 : AnnotatedLeaf := [⟨⟨2594457380284033,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8854806018204464,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18883206936802852,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16430977123861256,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23049710979143162,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2244435599632165,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6401 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done .done))
def c6443 : Cut := ⟨6443,[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6443 : AnnotatedLeaf := [⟨⟨13026782474523985,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨2896934983928924,[4, 12, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12281474206143067,[2, 6, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12383289496848432,[8, 0, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10362925344558112,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21106187531925413,[8, 9, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6443 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c6940 : Cut := ⟨6940,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(0,5439393586742556),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6940 : AnnotatedLeaf := [⟨⟨37687986570057998,[7, 1, 3, 4, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨291616074556793,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2713375903935647,[0, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1064045453011729,[0, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2457765712118919,[0, 9, 7, 1, 3, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27842804324246847,[0, 7, 1, 3, 5]⟩,.terminal⟩]
def t6940 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done .done) .done)
def c7188 : Cut := ⟨7188,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f7188 : AnnotatedLeaf := [⟨⟨8739126422799764,[7, 0, 9, 8, 3, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10800476792525020,[7, 0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21651121018818137,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1696168751786537,[7, 0, 9, 8, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20753428015799096,[7, 0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8417273036199379,[9, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t7188 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c6015,c6168,c6290,c6328,c6401,c6443,c6940,c7188]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6015,t6015,c6015.box),(f6168,t6168,c6168.box),(f6290,t6290,c6290.box),(f6328,t6328,c6328.box),(f6401,t6401,c6401.box),(f6443,t6443,c6443.box),(f6940,t6940,c6940.box),(f7188,t7188,c7188.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6015 : FifthStrict.CornerKernel.rawCheck f6015 t6015 c6015.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6015 : StrictCut c6015 := physical c6015 f6015 t6015 check6015
theorem check6168 : FifthStrict.CornerKernel.rawCheck f6168 t6168 c6168.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6168 : StrictCut c6168 := physical c6168 f6168 t6168 check6168
theorem check6290 : FifthStrict.CornerKernel.rawCheck f6290 t6290 c6290.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6290 : StrictCut c6290 := physical c6290 f6290 t6290 check6290
theorem check6328 : FifthStrict.CornerKernel.rawCheck f6328 t6328 c6328.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6328 : StrictCut c6328 := physical c6328 f6328 t6328 check6328
theorem check6401 : FifthStrict.CornerKernel.rawCheck f6401 t6401 c6401.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6401 : StrictCut c6401 := physical c6401 f6401 t6401 check6401
theorem check6443 : FifthStrict.CornerKernel.rawCheck f6443 t6443 c6443.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6443 : StrictCut c6443 := physical c6443 f6443 t6443 check6443
theorem check6940 : FifthStrict.CornerKernel.rawCheck f6940 t6940 c6940.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6940 : StrictCut c6940 := physical c6940 f6940 t6940 check6940
theorem check7188 : FifthStrict.CornerKernel.rawCheck f7188 t7188 c7188.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7188 : StrictCut c7188 := physical c7188 f7188 t7188 check7188
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6015
  · exact area6168
  · exact area6290
  · exact area6328
  · exact area6401
  · exact area6443
  · exact area6940
  · exact area7188
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0410
