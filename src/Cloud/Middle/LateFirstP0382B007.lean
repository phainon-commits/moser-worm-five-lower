import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(6458161865649291,7740603292659612),(5439393586742556,8159090380113834),(9050586573263109,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨20259691374508544,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨38290666173869056,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨13462090364033536,[0, 8, 3, 4, 12]⟩,.terminal⟩,⟨⟨45146125516800,[0, 8, 3, 4, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(9432317002704587,11790396253380733),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(17678029156913308,18357953355256127),(7534522176590839,8072702332061613),(11558711371827932,12238635570170752),(12916323731298582,13408544832716026),(2039772595028458,2719696793371278),(2152720621883097,3229080932824645)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,13422421684175851),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,(.rotate 6 .terminal)⟩] .done
def boxR03 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13669185076686556),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR04 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(12916323731298582,13612991682552018),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6]⟩,(.rotate 6 .terminal)⟩] .done
def boxR05 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(12916323731298582,13853013366564535),(0,1359848396685639),(2152720621883097,4305441243766194)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 5, 6]⟩,.terminal⟩] .done
def boxR06 : Box := [(9432317002704587,10611356628042660),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(18357953355256127,19037877553598947),(7265432098855452,7534522176590839),(9518938776799473,10878787173485113),(11839963420357033,12461192114684342),(2719696793371278,3399620991714097),(2152720621883097,2287265660750790)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(9432317002704587,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR07L : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]
def boxR07LL : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def boxR07LLL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def boxR07LLLL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def ruleR07LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 6]⟩,.terminal⟩] .done
def boxR07LLLR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def boxR07LLLRL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,1076360310941548)]
def ruleR07LLLRL : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR07LLLRR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(1076360310941548,2152720621883097)]
def boxR07LLLRRL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3059658892542687),(1076360310941548,2152720621883097)]
def boxR07LLLRRLL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3059658892542687),(1076360310941548,1614540466412322)]
def ruleR07LLLRRLL : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR07LLLRRLR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3059658892542687),(1614540466412322,2152720621883097)]
def boxR07LLLRRLRL : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,3059658892542687),(1614540466412322,2152720621883097)]
def ruleR07LLLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR07LLLRRLRR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,3059658892542687),(1614540466412322,2152720621883097)]
def ruleR07LLLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 5, 6]⟩,.terminal⟩] (.branch (1,3) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def boxR07LLLRRR : Box := [(9432317002704587,10611356628042660),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(3059658892542687,3399620991714097),(1076360310941548,2152720621883097)]
def ruleR07LLLRRR : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR07LLR : Box := [(10611356628042660,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,3399620991714097),(0,2152720621883097)]
def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR07LR : Box := [(9432317002704587,11790396253380733),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(3399620991714097,4079545190056917),(0,2152720621883097)]
def ruleR07LR : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR07R : Box := [(11790396253380733,14148475504056880),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(4305441243766194,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨57260274338985728,[0, 2, 10, 3, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2370894459982848,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨12426425238959360,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done
def boxR08 : Box := [(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(6614784090322310,8610882487532388),(13598483966856391,16318180760227669),(12916323731298582,14397411371824842),(2719696793371278,4079545190056917),(0,2152720621883097)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5, 6, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR09 : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,8545573087176113),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]
def boxR09L : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(4305441243766194,6425507165471153),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 3, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done
def boxR09R : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(6425507165471153,8545573087176113),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]
def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done
def boxR10 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,7479166181771014),(3229080932824645,4305441243766194)]
def boxR10L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,7479166181771014),(3229080932824645,3767261088295419)]
def ruleR10L : FullHigh.Rule := .corner [⟨⟨26168779403567616,[4, 0, 9, 2, 3, 11]⟩,.terminal⟩,⟨⟨26583825836454656,[0, 9, 3, 11, 4]⟩,.terminal⟩,⟨⟨19304988797905664,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done
def boxR10R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,11495636347046215),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,7479166181771014),(3767261088295419,4305441243766194)]
def boxR10RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,11053496487544437),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,7479166181771014),(3767261088295419,4305441243766194)]
def ruleR10RL : FullHigh.Rule := .corner [⟨⟨11909156275375616,[0, 9, 3, 11, 4]⟩,.terminal⟩,⟨⟨33194604820705024,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨26953832941847296,[9, 3, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done
def boxR10RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(11053496487544437,11495636347046215),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(6799241983428195,7479166181771014),(3767261088295419,4305441243766194)]
def ruleR10RR : FullHigh.Rule := .corner [⟨⟨26168779403567616,[4, 0, 9, 2, 3, 11]⟩,.terminal⟩,⟨⟨26583825836454656,[0, 9, 3, 11, 4]⟩,.terminal⟩,⟨⟨19304988797905664,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done
def boxR11 : Box := [(4716158501352293,5895198126690366),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(8610882487532388,11014618620550369),(10878787173485113,16318180760227669),(9288077594573013,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR12 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(20397725950284586,21757574346970226),(8610882487532388,11627335151293976),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]
def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 3, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR13 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(8610882487532388,10898582835719213),(10878787173485113,16318180760227669),(9004667150886499,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨52239816416174336,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨19817777621753600,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (2,0) (.branch (0,3) .done .done) .done)
def boxR14 : Box := [(4716158501352293,7074237752028440),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(12916323731298582,14300836901991450),(5439393586742556,6119317785085375),(2152720621883097,3229080932824645)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 6, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR15 : Box := [(4716158501352293,5895198126690366),(152096111668611465,155633230544625685),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(8072702332061613,8610882487532388),(13598483966856391,14958332363542030),(12916323731298582,14105915345511332),(5439393586742556,6119317785085375),(2152720621883097,2690900777353871)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07LLLL,boxR07LLLL),(ruleR07LLLRL,boxR07LLLRL),(ruleR07LLLRRLL,boxR07LLLRRLL),(ruleR07LLLRRLRL,boxR07LLLRRLRL),(ruleR07LLLRRLRR,boxR07LLLRRLRR),(ruleR07LLLRRR,boxR07LLLRRR),(ruleR07LLR,boxR07LLR),(ruleR07LR,boxR07LR),(ruleR07R,boxR07R),(ruleR08,boxR08),(ruleR09L,boxR09L),(ruleR09R,boxR09R),(ruleR10L,boxR10L),(ruleR10RL,boxR10RL),(ruleR10RR,boxR10RR),(ruleR11,boxR11),(ruleR12,boxR12),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((382,10627,5,0),boxR00),((382,10685,11,0),boxR01),((382,10722,6,0),boxR02),((382,10722,7,0),boxR03),((382,10723,7,0),boxR04),((382,10723,8,0),boxR05),((382,10839,0,0),boxR06),((382,10857,3,0),boxR07),((382,10857,5,0),boxR08),((382,11418,6,0),boxR09),((382,12434,0,0),boxR10),((382,12625,0,0),boxR11),((382,12640,0,0),boxR12),((382,12640,1,0),boxR13),((382,12647,0,0),boxR14),((382,12668,0,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 382 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (382,10627,5,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (382,10685,11,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (382,10722,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (382,10722,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (382,10723,7,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (382,10723,8,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (382,10839,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07LLLL : EfficientHigh.check ruleR07LLLL boxR07LLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLL boxR07LLLL).symm.trans geometryR07LLLL) hit
theorem geometryR07LLLRL : EfficientHigh.check ruleR07LLLRL boxR07LLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR07LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLRL boxR07LLLRL).symm.trans geometryR07LLLRL) hit
theorem geometryR07LLLRRLL : EfficientHigh.check ruleR07LLLRRLL boxR07LLLRRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR07LLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLRRLL boxR07LLLRRLL).symm.trans geometryR07LLLRRLL) hit
theorem geometryR07LLLRRLRL : EfficientHigh.check ruleR07LLLRRLRL boxR07LLLRRLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR07LLLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLRRLRL boxR07LLLRRLRL).symm.trans geometryR07LLLRRLRL) hit
theorem geometryR07LLLRRLRR : EfficientHigh.check ruleR07LLLRRLRR boxR07LLLRRLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR07LLLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLRRLRR boxR07LLLRRLRR).symm.trans geometryR07LLLRRLRR) hit
theorem areaR07LLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLRRLR 6 hit with left | right
  · exact areaR07LLLRRLRL p w left
  · exact areaR07LLLRRLRR p w right
theorem areaR07LLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLRRL 8 hit with left | right
  · exact areaR07LLLRRLL p w left
  · exact areaR07LLLRRLR p w right
theorem geometryR07LLLRRR : EfficientHigh.check ruleR07LLLRRR boxR07LLLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR07LLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLRRR boxR07LLLRRR).symm.trans geometryR07LLLRRR) hit
theorem areaR07LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLRR 7 hit with left | right
  · exact areaR07LLLRRL p w left
  · exact areaR07LLLRRR p w right
theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLR 8 hit with left | right
  · exact areaR07LLLRL p w left
  · exact areaR07LLLRR p w right
theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 4 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right
theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right
theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : stationaryView.lookup (382,10857,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (382,10857,5,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit
theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right
theorem source_R09 : stationaryView.lookup (382,11418,6,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit
theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit
theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit
theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right
theorem source_R10 : stationaryView.lookup (382,12434,0,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (382,12625,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit
theorem source_R12 : stationaryView.lookup (382,12640,0,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (382,12640,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (382,12647,0,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (382,12668,0,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0382B007
