import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0386B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(141484755040568805,169781706048682566),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def boxR00L : Box := [(66026219018932111,75458536021636699),(141484755040568805,169781706048682566),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(66026219018932111,75458536021636699),(141484755040568805,169781706048682566),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done
def boxR01 : Box := [(61310060517579817,66026219018932111),(113187804032455044,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01L : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01LL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01LLL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LLR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01LR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01LRL : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01LRR : Box := [(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01R : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01RL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01RLL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RLR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01RR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR01RRL : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01RRR : Box := [(61310060517579817,66026219018932111),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-1359848396685640,0),(4305441243766194,6458161865649291)]
def boxR02 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR02L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR02LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)))) .done)
def boxR02LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR02LRL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR02LRR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 10, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨18111130471176704,[0, 2, 1, 9, 4]⟩,.terminal⟩,⟨⟨53946463566751232,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩] .done
def boxR03 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR03L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def boxR03LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 9, 6, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)
def boxR03LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨18111130471176704,[0, 2, 1, 9, 4]⟩,.terminal⟩,⟨⟨53946463566751232,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩] .done
def boxR03R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 9, 6, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,0) .done .done)
def boxR04 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04LL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 2, 1, 9, 6, 10]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR04R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04RL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04RLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04RLR : Box := [(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR04RR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 1, 9, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(4305441243766194,6458161865649291)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def boxR05LL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def boxR05LLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 9, 3, 10]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05LLR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 1, 6, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def boxR05R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR05RL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 6, 10, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,3) (.branch (0,0) .done .done) .done) .done)) .done)) .done) .done)
def boxR05RR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR05RRL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def boxR05RRR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,6458161865649291)]
def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 9, 6, 10, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(4305441243766194,6458161865649291)]
def boxR06L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(4305441243766194,6458161865649291)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 9, 6, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR06R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(4305441243766194,6458161865649291)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 8, 5, 1, 6, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01LLL,boxR01LLL),(ruleR01LRL,boxR01LRL),(ruleR01RLL,boxR01RLL),(ruleR01RRL,boxR01RRL),(ruleR02LL,boxR02LL),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04RR,boxR04RR),(ruleR05LLL,boxR05LLL),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05RL,boxR05RL),(ruleR05RRR,boxR05RRR),(ruleR06L,boxR06L),(ruleR06R,boxR06R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((386,1978,3,0),boxR00),((386,2114,0,0),boxR01),((386,2164,0,0),boxR02),((386,2164,1,0),boxR03),((386,2178,0,0),boxR04),((386,2179,0,0),boxR05),((386,2179,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((386,2114,0,0),boxR01LLR),((386,2114,1,0),boxR01LRR),((386,2114,2,0),boxR01RLR),((386,2114,3,0),boxR01RRR),((386,2164,0,0),boxR02LRL),((386,2178,0,0),boxR04RLL),((386,2178,1,0),boxR04RLR),((386,2179,0,0),boxR05RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 386 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 386 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 386 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 386 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (386,1978,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem exactR01LLR : native3View.lookup (386,2114,0,0) = some boxR01LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2114,0,0),boxR01LLR,exactR01LLR,hit⟩
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)
theorem exactR01LRR : native3View.lookup (386,2114,1,0) = some boxR01LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2114,1,0),boxR01LRR,exactR01LRR,hit⟩
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem exactR01RLR : native3View.lookup (386,2114,2,0) = some boxR01RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2114,2,0),boxR01RLR,exactR01RLR,hit⟩
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)
theorem exactR01RRR : native3View.lookup (386,2114,3,0) = some boxR01RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2114,3,0),boxR01RRR,exactR01RRR,hit⟩
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (386,2114,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem exactR02LRL : native3View.lookup (386,2164,0,0) = some boxR02LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2164,0,0),boxR02LRL,exactR02LRL,hit⟩
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)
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
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (386,2164,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (386,2164,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem exactR04RLL : native3View.lookup (386,2178,0,0) = some boxR04RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2178,0,0),boxR04RLL,exactR04RLL,hit⟩
theorem exactR04RLR : native3View.lookup (386,2178,1,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2178,1,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (386,2178,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem exactR05RRL : native3View.lookup (386,2179,0,0) = some boxR05RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,2179,0,0),boxR05RRL,exactR05RRL,hit⟩
theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (386,2179,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (386,2179,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0386B008
