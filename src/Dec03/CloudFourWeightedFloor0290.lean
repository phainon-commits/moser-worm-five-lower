import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0290
def c17161 : Cut := ⟨17161,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(7534522176590839,8610882487532388),(-11558711371827934,-10878787173485114),(6593178341325977,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f17161 : AnnotatedLeaf := [⟨⟨35428096884659719,[4, 7, 12, 9, 8, 5, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨20387561974443958,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨16241935178824257,[4, 7, 12, 9, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩]
def t17161 : CornerProof.Search := .done
def c17172 : Cut := ⟨17172,[(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17172 : AnnotatedLeaf := [⟨⟨31106601497172251,[0, 2, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6964200587184259,[0, 2, 5, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33986791953571424,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17172 : CornerProof.Search := .done
def c17179 : Cut := ⟨17179,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17179 : AnnotatedLeaf := [⟨⟨5393241850682768,[4, 9, 2, 5, 1]⟩,.terminal⟩,⟨⟨22191377492209993,[2, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44472974695035174,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t17179 : CornerProof.Search := .done
def c17180 : Cut := ⟨17180,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17180 : AnnotatedLeaf := [⟨⟨34489280397448144,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12085341073276795,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨25482972567202995,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17180 : CornerProof.Search := .done
def c17181 : Cut := ⟨17181,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17181 : AnnotatedLeaf := [⟨⟨4923147402608957,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47706625736646487,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19427820898672491,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩]
def t17181 : CornerProof.Search := .done
def c17186 : Cut := ⟨17186,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17186 : AnnotatedLeaf := [⟨⟨34489280397448144,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12085341073276795,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨25482972567202995,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17186 : CornerProof.Search := .done
def c17188 : Cut := ⟨17188,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17188 : AnnotatedLeaf := [⟨⟨43558499335147204,[0, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨521894130411886,[0, 8, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27977200572368845,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t17188 : CornerProof.Search := .done
def c17189 : Cut := ⟨17189,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17189 : AnnotatedLeaf := [⟨⟨4923147402608957,[4, 0, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨47706625736646487,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19427820898672491,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩]
def t17189 : CornerProof.Search := .done
def c17195 : Cut := ⟨17195,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17195 : AnnotatedLeaf := [⟨⟨4477449133860597,[0, 8, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8628646341787400,[0, 9, 2, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨58951498562279938,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17195 : CornerProof.Search := .done
def c17205 : Cut := ⟨17205,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17205 : AnnotatedLeaf := [⟨⟨15134241271633662,[4, 9, 8, 5, 10, 1, 11, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15072122077138227,[8, 2, 10, 1, 6, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41851230689156046,[4, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17205 : CornerProof.Search := .done
def c17206 : Cut := ⟨17206,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17206 : AnnotatedLeaf := [⟨⟨20287141430528791,[4, 8, 2, 5, 1, 11, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21391325052025829,[4, 0, 9, 8, 5, 10, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30379127555373315,[8, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t17206 : CornerProof.Search := .done
def c17207 : Cut := ⟨17207,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17207 : AnnotatedLeaf := [⟨⟨25988696180879236,[4, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨14708453092578734,[4, 8, 2, 10, 1, 6, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31360444764469965,[4, 9, 8, 2, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t17207 : CornerProof.Search := .done
def c17210 : Cut := ⟨17210,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f17210 : AnnotatedLeaf := [⟨⟨16300316241513786,[4, 7, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10356860761271098,[4, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨45400417035143050,[4, 8, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17210 : CornerProof.Search := .done
def c17211 : Cut := ⟨17211,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17211 : AnnotatedLeaf := [⟨⟨16300316241513786,[4, 7, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10356860761271098,[4, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨45400417035143050,[4, 8, 2, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17211 : CornerProof.Search := .done
def c17215 : Cut := ⟨17215,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(762586958855272,2152720621883097)]⟩
def f17215 : AnnotatedLeaf := [⟨⟨15405430948138695,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26232438316354681,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30419724773434559,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17215 : CornerProof.Search := .done
def c17216 : Cut := ⟨17216,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8341792409797000,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-1359848396685640,0),(807837686759210,2152720621883097)]⟩
def f17216 : AnnotatedLeaf := [⟨⟨15405430948138695,[0, 2, 3, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26232438316354681,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨30419724773434559,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17216 : CornerProof.Search := .done
def c17219 : Cut := ⟨17219,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f17219 : AnnotatedLeaf := [⟨⟨22336874024363556,[4, 12, 9, 2, 3, 1, 6]⟩,.terminal⟩,⟨⟨6752870003332230,[4, 7, 12, 9, 5, 1, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨42967850010232149,[4, 7, 12, 9, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t17219 : CornerProof.Search := .done
def c17220 : Cut := ⟨17220,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f17220 : AnnotatedLeaf := [⟨⟨18231031811679264,[0, 9, 2, 8, 3, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩,⟨⟨27130440399729295,[4, 7, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26696121826519375,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t17220 : CornerProof.Search := .done
def cuts : List Cut := [c17161,c17172,c17179,c17180,c17181,c17186,c17188,c17189,c17195,c17205,c17206,c17207,c17210,c17211,c17215,c17216,c17219,c17220]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17161,t17161,c17161.box),(f17172,t17172,c17172.box),(f17179,t17179,c17179.box),(f17180,t17180,c17180.box),(f17181,t17181,c17181.box),(f17186,t17186,c17186.box),(f17188,t17188,c17188.box),(f17189,t17189,c17189.box),(f17195,t17195,c17195.box),(f17205,t17205,c17205.box),(f17206,t17206,c17206.box),(f17207,t17207,c17207.box),(f17210,t17210,c17210.box),(f17211,t17211,c17211.box),(f17215,t17215,c17215.box),(f17216,t17216,c17216.box),(f17219,t17219,c17219.box),(f17220,t17220,c17220.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17161 : FifthStrict.CornerKernel.rawCheck f17161 t17161 c17161.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17161 : StrictCut c17161 := physical c17161 f17161 t17161 check17161
theorem check17172 : FifthStrict.CornerKernel.rawCheck f17172 t17172 c17172.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17172 : StrictCut c17172 := physical c17172 f17172 t17172 check17172
theorem check17179 : FifthStrict.CornerKernel.rawCheck f17179 t17179 c17179.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17179 : StrictCut c17179 := physical c17179 f17179 t17179 check17179
theorem check17180 : FifthStrict.CornerKernel.rawCheck f17180 t17180 c17180.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17180 : StrictCut c17180 := physical c17180 f17180 t17180 check17180
theorem check17181 : FifthStrict.CornerKernel.rawCheck f17181 t17181 c17181.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17181 : StrictCut c17181 := physical c17181 f17181 t17181 check17181
theorem check17186 : FifthStrict.CornerKernel.rawCheck f17186 t17186 c17186.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17186 : StrictCut c17186 := physical c17186 f17186 t17186 check17186
theorem check17188 : FifthStrict.CornerKernel.rawCheck f17188 t17188 c17188.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17188 : StrictCut c17188 := physical c17188 f17188 t17188 check17188
theorem check17189 : FifthStrict.CornerKernel.rawCheck f17189 t17189 c17189.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17189 : StrictCut c17189 := physical c17189 f17189 t17189 check17189
theorem check17195 : FifthStrict.CornerKernel.rawCheck f17195 t17195 c17195.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17195 : StrictCut c17195 := physical c17195 f17195 t17195 check17195
theorem check17205 : FifthStrict.CornerKernel.rawCheck f17205 t17205 c17205.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17205 : StrictCut c17205 := physical c17205 f17205 t17205 check17205
theorem check17206 : FifthStrict.CornerKernel.rawCheck f17206 t17206 c17206.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17206 : StrictCut c17206 := physical c17206 f17206 t17206 check17206
theorem check17207 : FifthStrict.CornerKernel.rawCheck f17207 t17207 c17207.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17207 : StrictCut c17207 := physical c17207 f17207 t17207 check17207
theorem check17210 : FifthStrict.CornerKernel.rawCheck f17210 t17210 c17210.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17210 : StrictCut c17210 := physical c17210 f17210 t17210 check17210
theorem check17211 : FifthStrict.CornerKernel.rawCheck f17211 t17211 c17211.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17211 : StrictCut c17211 := physical c17211 f17211 t17211 check17211
theorem check17215 : FifthStrict.CornerKernel.rawCheck f17215 t17215 c17215.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17215 : StrictCut c17215 := physical c17215 f17215 t17215 check17215
theorem check17216 : FifthStrict.CornerKernel.rawCheck f17216 t17216 c17216.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17216 : StrictCut c17216 := physical c17216 f17216 t17216 check17216
theorem check17219 : FifthStrict.CornerKernel.rawCheck f17219 t17219 c17219.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17219 : StrictCut c17219 := physical c17219 f17219 t17219 check17219
theorem check17220 : FifthStrict.CornerKernel.rawCheck f17220 t17220 c17220.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17220 : StrictCut c17220 := physical c17220 f17220 t17220 check17220
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17161
  · exact area17172
  · exact area17179
  · exact area17180
  · exact area17181
  · exact area17186
  · exact area17188
  · exact area17189
  · exact area17195
  · exact area17205
  · exact area17206
  · exact area17207
  · exact area17210
  · exact area17211
  · exact area17215
  · exact area17216
  · exact area17219
  · exact area17220
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0290
