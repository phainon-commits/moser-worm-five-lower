import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0509
def c20071 : Cut := ⟨20071,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-5321224897127877),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20071 : AnnotatedLeaf := [⟨⟨7270911581749790,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨18243215832325571,[4, 9, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5571677139621843,[8, 5, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40971789484230730,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t20071 : CornerProof.Search := .done
def c20072 : Cut := ⟨20072,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5832830932493404),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20072 : AnnotatedLeaf := [⟨⟨981125967260947,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27693322879549265,[2, 1, 6, 4, 0]⟩,.terminal⟩,⟨⟨22965596181102053,[8, 5, 1, 6, 4, 12, 9]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20417549010015669,[4, 0, 8, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t20072 : CornerProof.Search := .done
def c20088 : Cut := ⟨20088,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-13598483966856393),(-16990464421658671,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]⟩
def f20088 : AnnotatedLeaf := [⟨⟨2410446640577950,[4, 9, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46799695239199853,[4, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1208713321769811,[8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21638738836380320,[4, 7, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t20088 : CornerProof.Search := .done
def c20095 : Cut := ⟨20095,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f20095 : AnnotatedLeaf := [⟨⟨10696898674038635,[4, 8, 10, 1]⟩,.terminal⟩,⟨⟨4931795466815013,[4, 7, 8, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12698041319004150,[0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43730858578070137,[8, 5, 10, 1, 11, 6, 0, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20095 : CornerProof.Search := .done
def c20097 : Cut := ⟨20097,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17182642745533765,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f20097 : AnnotatedLeaf := [⟨⟨596923234915826,[0, 7, 2, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49977756607279315,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨3241447453871987,[4, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨18241466741860805,[4, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t20097 : CornerProof.Search := .done
def c20131 : Cut := ⟨20131,[(7074237752028440,8253277377366513),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,0),(6996342021120065,7534522176590839),(-8159090380113836,-5439393586742557),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20131 : AnnotatedLeaf := [⟨⟨31175248821457146,[9, 2, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨15096456935451152,[9, 2, 10, 1, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6541703206391449,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨19244185074628187,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20131 : CornerProof.Search := .done
def c20150 : Cut := ⟨20150,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20150 : AnnotatedLeaf := [⟨⟨36255692331358565,[9, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4911780100976692,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1243977803888814,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨29646143801703863,[4, 12, 0, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t20150 : CornerProof.Search := .done
def c20158 : Cut := ⟨20158,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20158 : AnnotatedLeaf := [⟨⟨25041025281553305,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4694143761764547,[0, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨19369903834200875,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨22952521160409206,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20158 : CornerProof.Search := .done
def c20161 : Cut := ⟨20161,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20161 : AnnotatedLeaf := [⟨⟨5546263789727276,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7887080312495248,[4, 7, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨47697375054781492,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10926874880923918,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t20161 : CornerProof.Search := .done
def c20164 : Cut := ⟨20164,[(0,2358079250676146),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20164 : AnnotatedLeaf := [⟨⟨5546263789727276,[0, 9, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7887080312495248,[4, 7, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨47697375054781492,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10926874880923918,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩]
def t20164 : CornerProof.Search := .done
def c20167 : Cut := ⟨20167,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20167 : AnnotatedLeaf := [⟨⟨11330477607638479,[4, 0, 9, 8, 5, 1, 6]⟩,.terminal⟩,⟨⟨20135915238785302,[4, 7, 0, 9, 2, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨4222673729526409,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨36368527461977745,[9, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩]
def t20167 : CornerProof.Search := .done
def c20168 : Cut := ⟨20168,[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20168 : AnnotatedLeaf := [⟨⟨4682418113022988,[9, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13915131047850494,[4, 7, 12, 0, 2, 8, 3, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨9735062019317356,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨43724982857737096,[9, 8, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t20168 : CornerProof.Search := .done
def c20176 : Cut := ⟨20176,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20176 : AnnotatedLeaf := [⟨⟨11378317436953793,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21023247439747907,[0, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9185210479167477,[0, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨30470818682058757,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 7 .terminal)⟩]
def t20176 : CornerProof.Search := .done
def c20184 : Cut := ⟨20184,[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20184 : AnnotatedLeaf := [⟨⟨9548563491177114,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7100195532930387,[0, 9, 2, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9083517109911224,[7, 0, 9, 2, 5, 3, 10, 1, 11, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨46325317903909209,[0, 9, 8, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20184 : CornerProof.Search := .done
def c20185 : Cut := ⟨20185,[(0,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20185 : AnnotatedLeaf := [⟨⟨16966058459466488,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18337365708328925,[0, 9, 8, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18128750686757194,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18625419183375327,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20185 : CornerProof.Search := .done
def c20187 : Cut := ⟨20187,[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20187 : AnnotatedLeaf := [⟨⟨16966058459466488,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18337365708328925,[0, 9, 8, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 10 .terminal)⟩,⟨⟨18128750686757194,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18625419183375327,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20187 : CornerProof.Search := .done
def c20189 : Cut := ⟨20189,[(0,4716158501352293),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(8341792409797000,8610882487532388),(-1359848396685640,0),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(0,2152720621883097)]⟩
def f20189 : AnnotatedLeaf := [⟨⟨16966058459466488,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨18337365708328925,[0, 9, 8, 5, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 8 true (.side 5 true) (.cut 0 5 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18128750686757194,[0, 9, 2, 5, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18625419183375327,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20189 : CornerProof.Search := .done
def c20199 : Cut := ⟨20199,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20199 : AnnotatedLeaf := [⟨⟨17736318598372019,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2916095962874738,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48084435951978330,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3320743524702848,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20199 : CornerProof.Search := .done
def cuts : List Cut := [c20071,c20072,c20088,c20095,c20097,c20131,c20150,c20158,c20161,c20164,c20167,c20168,c20176,c20184,c20185,c20187,c20189,c20199]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20071,t20071,c20071.box),(f20072,t20072,c20072.box),(f20088,t20088,c20088.box),(f20095,t20095,c20095.box),(f20097,t20097,c20097.box),(f20131,t20131,c20131.box),(f20150,t20150,c20150.box),(f20158,t20158,c20158.box),(f20161,t20161,c20161.box),(f20164,t20164,c20164.box),(f20167,t20167,c20167.box),(f20168,t20168,c20168.box),(f20176,t20176,c20176.box),(f20184,t20184,c20184.box),(f20185,t20185,c20185.box),(f20187,t20187,c20187.box),(f20189,t20189,c20189.box),(f20199,t20199,c20199.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20071 : FifthStrict.CornerKernel.rawCheck f20071 t20071 c20071.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20071 : StrictCut c20071 := physical c20071 f20071 t20071 check20071
theorem check20072 : FifthStrict.CornerKernel.rawCheck f20072 t20072 c20072.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20072 : StrictCut c20072 := physical c20072 f20072 t20072 check20072
theorem check20088 : FifthStrict.CornerKernel.rawCheck f20088 t20088 c20088.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20088 : StrictCut c20088 := physical c20088 f20088 t20088 check20088
theorem check20095 : FifthStrict.CornerKernel.rawCheck f20095 t20095 c20095.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20095 : StrictCut c20095 := physical c20095 f20095 t20095 check20095
theorem check20097 : FifthStrict.CornerKernel.rawCheck f20097 t20097 c20097.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20097 : StrictCut c20097 := physical c20097 f20097 t20097 check20097
theorem check20131 : FifthStrict.CornerKernel.rawCheck f20131 t20131 c20131.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20131 : StrictCut c20131 := physical c20131 f20131 t20131 check20131
theorem check20150 : FifthStrict.CornerKernel.rawCheck f20150 t20150 c20150.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20150 : StrictCut c20150 := physical c20150 f20150 t20150 check20150
theorem check20158 : FifthStrict.CornerKernel.rawCheck f20158 t20158 c20158.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20158 : StrictCut c20158 := physical c20158 f20158 t20158 check20158
theorem check20161 : FifthStrict.CornerKernel.rawCheck f20161 t20161 c20161.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20161 : StrictCut c20161 := physical c20161 f20161 t20161 check20161
theorem check20164 : FifthStrict.CornerKernel.rawCheck f20164 t20164 c20164.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20164 : StrictCut c20164 := physical c20164 f20164 t20164 check20164
theorem check20167 : FifthStrict.CornerKernel.rawCheck f20167 t20167 c20167.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20167 : StrictCut c20167 := physical c20167 f20167 t20167 check20167
theorem check20168 : FifthStrict.CornerKernel.rawCheck f20168 t20168 c20168.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20168 : StrictCut c20168 := physical c20168 f20168 t20168 check20168
theorem check20176 : FifthStrict.CornerKernel.rawCheck f20176 t20176 c20176.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20176 : StrictCut c20176 := physical c20176 f20176 t20176 check20176
theorem check20184 : FifthStrict.CornerKernel.rawCheck f20184 t20184 c20184.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20184 : StrictCut c20184 := physical c20184 f20184 t20184 check20184
theorem check20185 : FifthStrict.CornerKernel.rawCheck f20185 t20185 c20185.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20185 : StrictCut c20185 := physical c20185 f20185 t20185 check20185
theorem check20187 : FifthStrict.CornerKernel.rawCheck f20187 t20187 c20187.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20187 : StrictCut c20187 := physical c20187 f20187 t20187 check20187
theorem check20189 : FifthStrict.CornerKernel.rawCheck f20189 t20189 c20189.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20189 : StrictCut c20189 := physical c20189 f20189 t20189 check20189
theorem check20199 : FifthStrict.CornerKernel.rawCheck f20199 t20199 c20199.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20199 : StrictCut c20199 := physical c20199 f20199 t20199 check20199
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20071
  · exact area20072
  · exact area20088
  · exact area20095
  · exact area20097
  · exact area20131
  · exact area20150
  · exact area20158
  · exact area20161
  · exact area20164
  · exact area20167
  · exact area20168
  · exact area20176
  · exact area20184
  · exact area20185
  · exact area20187
  · exact area20189
  · exact area20199
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0509
