import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1001
def c26057 : Cut := ⟨26057,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26057 : AnnotatedLeaf := [⟨⟨810194834775378,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4761846766585431,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15400821078965550,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40013900607942218,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11070830749659356,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26057 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done (.branch (2,2) (.branch (0,0) .done .done) .done))) .done) .done) .done)
def c26065 : Cut := ⟨26065,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-341923371773133)]⟩
def f26065 : AnnotatedLeaf := [⟨⟨9831442654222787,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10336698830286503,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨36737971646526596,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9173042761780638,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5978438145111409,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t26065 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)))))
def c26304 : Cut := ⟨26304,[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-19037877553598949,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f26304 : AnnotatedLeaf := [⟨⟨17792729174094987,[0, 7, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29143335494167209,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13626334587240020,[0, 9, 8, 10, 1, 6, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7728632364562090,[0, 9, 8, 5, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3766562417863628,[2, 10, 1, 11, 6, 12, 4, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t26304 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))))) (.branch (2,0) .done .done))
def c26490 : Cut := ⟨26490,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(12916323731298582,13992684042240130),(2719696793371278,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f26490 : AnnotatedLeaf := [⟨⟨17865188255181706,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20774888094869561,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4872291093419735,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20270238067791542,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8274988526665390,[0, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩]
def t26490 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (0,1) (.branch (1,0) (.branch (1,3) .done .done) (.branch (2,1) .done (.branch (1,3) .done .done))) .done) .done) .done)
def c26544 : Cut := ⟨26544,[(9432317002704587,14148475504056880),(141484755040568805,169781706048682566),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,15632033938279713),(0,1359848396685639),(2152720621883097,4305441243766194)]⟩
def f26544 : AnnotatedLeaf := [⟨⟨11370574776416824,[0, 9, 2, 3, 11, 6, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25545440376338385,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨4906220137020725,[0, 9, 2, 3, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11569046394382409,[0, 9, 8, 1, 3, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18666312353769590,[0, 9, 8, 1, 3, 6, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t26544 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) (.branch (1,2) (.branch (0,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done) .done)) .done)
def c26968 : Cut := ⟨26968,[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f26968 : AnnotatedLeaf := [⟨⟨4170169323918643,[0, 9, 6, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨4245014826269898,[0, 9, 6, 7, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨3762127345008187,[2, 10, 11, 5, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨34904340425729923,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24975942117001283,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t26968 : CornerProof.Search := (.branch (2,3) (.branch (0,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done))) .done) .done)
def c28658 : Cut := ⟨28658,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,0),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28658 : AnnotatedLeaf := [⟨⟨4782841827472292,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨12549981482057876,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8958800474668725,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20563296683302003,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25202673570427038,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t28658 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done))) .done)
def c29121 : Cut := ⟨29121,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29121 : AnnotatedLeaf := [⟨⟨26528225011809393,[7, 0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5076217615165253,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3256208019650332,[9, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24079570338844644,[7, 0, 2, 5, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13117373052458312,[9, 8, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t29121 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (2,3) .done .done)))) .done) .done) .done)
def cuts : List Cut := [c26057,c26065,c26304,c26490,c26544,c26968,c28658,c29121]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26057,t26057,c26057.box),(f26065,t26065,c26065.box),(f26304,t26304,c26304.box),(f26490,t26490,c26490.box),(f26544,t26544,c26544.box),(f26968,t26968,c26968.box),(f28658,t28658,c28658.box),(f29121,t29121,c29121.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26057 : FifthStrict.CornerKernel.rawCheck f26057 t26057 c26057.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26057 : StrictCut c26057 := physical c26057 f26057 t26057 check26057
theorem check26065 : FifthStrict.CornerKernel.rawCheck f26065 t26065 c26065.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26065 : StrictCut c26065 := physical c26065 f26065 t26065 check26065
theorem check26304 : FifthStrict.CornerKernel.rawCheck f26304 t26304 c26304.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26304 : StrictCut c26304 := physical c26304 f26304 t26304 check26304
theorem check26490 : FifthStrict.CornerKernel.rawCheck f26490 t26490 c26490.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26490 : StrictCut c26490 := physical c26490 f26490 t26490 check26490
theorem check26544 : FifthStrict.CornerKernel.rawCheck f26544 t26544 c26544.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26544 : StrictCut c26544 := physical c26544 f26544 t26544 check26544
theorem check26968 : FifthStrict.CornerKernel.rawCheck f26968 t26968 c26968.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26968 : StrictCut c26968 := physical c26968 f26968 t26968 check26968
theorem check28658 : FifthStrict.CornerKernel.rawCheck f28658 t28658 c28658.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28658 : StrictCut c28658 := physical c28658 f28658 t28658 check28658
theorem check29121 : FifthStrict.CornerKernel.rawCheck f29121 t29121 c29121.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29121 : StrictCut c29121 := physical c29121 f29121 t29121 check29121
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26057
  · exact area26065
  · exact area26304
  · exact area26490
  · exact area26544
  · exact area26968
  · exact area28658
  · exact area29121
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1001
