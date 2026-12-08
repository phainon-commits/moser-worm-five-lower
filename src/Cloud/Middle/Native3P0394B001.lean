import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0394B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR00LL : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR00LLL : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 9, 6, 10, 0]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR00LR : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 9, 6, 10, 0]⟩,.terminal⟩] .done
def boxR00R : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 3, 4, 10, 11]⟩,(.cut 0 2 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal)))⟩] (.branch (0,3) .done .done)
def boxR00RR : Box := [(56593902016227524,75458536021636699),(141484755040568805,145021873916583025),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 9, 6, 10, 0]⟩,.terminal⟩] .done
def boxR01 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01L : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01LLL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01R : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01RLL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 9, 10, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR01RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02 : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02L : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02LLL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02LLR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 11]⟩,(.rotate 2 .terminal)⟩] .done
def boxR02LRR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02R : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02RLL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02RLR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR02RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR02RRR : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03 : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR03L : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR03RL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]
def boxR03RRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 9, 3, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done
def boxR03RRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(6458161865649291,8610882487532388)]
def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 9, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR04L : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩] .done
def boxR05 : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def boxR05L : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(56593902016227524,75458536021636699),(148558992792597245,152096111668611465),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(0,2152720621883097)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩] .done
def boxR06 : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR06L : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def boxR06LL : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 3, 4]⟩,.terminal⟩] .done
def boxR06LR : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 4]⟩,.terminal⟩] .done
def boxR06R : Box := [(56593902016227524,61310060517579817),(148558992792597245,155633230544625685),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LR,boxR00LR),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LRL,boxR01LRL),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RRL,boxR01RRL),(ruleR02LLL,boxR02LLL),(ruleR02LLR,boxR02LLR),(ruleR02LRL,boxR02LRL),(ruleR02RLL,boxR02RLL),(ruleR02RLR,boxR02RLR),(ruleR02RRL,boxR02RRL),(ruleR02RRR,boxR02RRR),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RRL,boxR03RRL),(ruleR03RRR,boxR03RRR),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06LL,boxR06LL),(ruleR06LR,boxR06LR),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((394,536,0,0),boxR00),((394,564,0,0),boxR01),((394,564,1,0),boxR02),((394,570,0,0),boxR03),((394,671,0,0),boxR04),((394,671,1,0),boxR05),((394,701,0,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((394,536,0,0),boxR00LLR),((394,564,0,0),boxR01LRR),((394,564,1,0),boxR01RRR),((394,564,2,0),boxR02LRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 394 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 394 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 394 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 394 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem exactR00LLR : native3View.lookup (394,536,0,0) = some boxR00LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(394,536,0,0),boxR00LLR,exactR00LLR,hit⟩
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (394,536,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem exactR01LRR : native3View.lookup (394,564,0,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(394,564,0,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (394,564,1,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(394,564,1,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (394,564,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)
theorem exactR02LRR : native3View.lookup (394,564,2,0) = some boxR02LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(394,564,2,0),boxR02LRR,exactR02LRR,hit⟩
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)
theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right
theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)
theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (394,564,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)
theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (394,570,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (394,671,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (394,671,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)
theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (394,701,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0394B001
