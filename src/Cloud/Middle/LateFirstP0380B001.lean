import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0380B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,4305441243766194),(10878787173485113,16318180760227669),(2159913410919963,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def boxR00L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3229080932824645,3767261088295419),(10878787173485113,16318180760227669),(2159913410919963,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(16318180760227669,19037877553598947),(3767261088295419,4305441243766194),(10878787173485113,16318180760227669),(2159913410919963,4305441243766194),(5439393586742556,10878787173485113),(-4305441243766195,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 11, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)
def boxR01 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01L : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(2152720621883097,3229080932824645),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3229080932824645,3767261088295419),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLLL : Box := [(9432317002704587,11790396253380733),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLLR : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLLRL : Box := [(11790396253380733,12969435878718806),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR01RRLLRR : Box := [(12969435878718806,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def boxR01RRLLRRL : Box := [(12969435878718806,14148475504056880),(141484755040568805,148558992792597245),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done
def boxR01RRLLRRR : Box := [(12969435878718806,14148475504056880),(148558992792597245,155633230544625685),(14148475504056880,21222713256085320),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR01RRLR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(21222713256085320,28296951008113761),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩] .done
def boxR01RRR : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(14148475504056880,28296951008113761),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(2570543698608260,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(3988346036594769,8610882487532388),(0,5439393586742556),(-4305441243766195,0)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done))
def boxR03 : Box := [(9432317002704587,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(8159090380113834,9518938776799473),(3136850815335799,4305441243766194),(5439393586742556,9151875771474404),(8610882487532388,11448697169914549),(0,5439393586742556),(-3290182890265048,0)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(9432317002704587,14148475504056880),(155633230544625685,169781706048682566),(0,14148475504056880),(8159090380113834,9518938776799473),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,13103975397116215),(0,5439393586742556),(-4305441243766195,0)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 4 6 true (.side 6 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR05 : Box := [(0,589519812669036),(116724922908469264,120262041784483484),(2652839157010665,3537118876014220),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(4949293140317649,6458161865649291),(0,2719696793371278),(-269090077735388,0)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done
def boxR06 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(884279719003555,1768559438007110),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4439301915634512,6458161865649291),(0,1359848396685639),(-538180155470775,0)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done
def boxR07 : Box := [(2358079250676146,4716158501352293),(134410517288540364,141484755040568805),(0,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(7161949827769614,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done
def boxR08 : Box := [(2358079250676146,2947599063345182),(116724922908469264,120262041784483484),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(4607869848247139,6458161865649291),(1359848396685639,2719696793371278),(-134545038867694,0)]
def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done
def boxR09 : Box := [(2358079250676146,3537118876014219),(113187804032455044,116724922908469264),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(5047150955900857,6458161865649291),(1359848396685639,2719696793371278),(-269090077735388,0)]
def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done
def boxR10 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(-538180155470775,0)]
def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 1, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)) .done)
def boxR11 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,5439393586742556),(-538180155470775,0)]
def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (1,1) (.branch (2,3) (.branch (1,3) .done (.branch (0,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)) .done) .done) .done))
def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,0)]
def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR12L : FullHigh.Rule := .corner [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]
def boxR12RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,-538180155470775)]
def ruleR12RL : FullHigh.Rule := .corner [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR12RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-538180155470775,0)]
def boxR12RRL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-538180155470775,0)]
def boxR12RRLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-538180155470775,0)]
def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def boxR12RRLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-538180155470775,0)]
def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 6, 4, 7]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR12RRR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-538180155470775,0)]
def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨151042195490304,[4, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨13960426099974400,[2, 3, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨26753764625906688,[0, 2, 10, 3, 1, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31192361116556544,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done
def boxR13 : Box := [(4716158501352293,7074237752028440),(141484755040568805,148558992792597245),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(5758759328702116,8610882487532388),(0,5439393586742556),(-538180155470775,0)]
def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR14 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(6049978653854521,8610882487532388),(1359848396685639,2719696793371278),(-1076360310941549,0)]
def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] (.branch (1,0) .done .done)
def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(7534522176590839,8610882487532388),(10878787173485113,16318180760227669),(5036129026316815,8610882487532388),(0,1359848396685639),(-1076360310941549,0)]
def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRLLL,boxR01RRLLL),(ruleR01RRLLRL,boxR01RRLLRL),(ruleR01RRLLRRL,boxR01RRLLRRL),(ruleR01RRLLRRR,boxR01RRLLRRR),(ruleR01RRLR,boxR01RRLR),(ruleR01RRR,boxR01RRR),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07),(ruleR08,boxR08),(ruleR09,boxR09),(ruleR10,boxR10),(ruleR11,boxR11),(ruleR12L,boxR12L),(ruleR12RL,boxR12RL),(ruleR12RRLL,boxR12RRLL),(ruleR12RRLR,boxR12RRLR),(ruleR12RRR,boxR12RRR),(ruleR13,boxR13),(ruleR14,boxR14),(ruleR15,boxR15)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((380,224,2,0),boxR00),((380,355,3,0),boxR01),((380,355,6,0),boxR02),((380,355,7,0),boxR03),((380,355,9,0),boxR04),((380,415,0,0),boxR05),((380,429,0,0),boxR06),((380,1304,2,0),boxR07),((380,1349,0,0),boxR08),((380,1349,1,0),boxR09),((380,1661,1,0),boxR10),((380,1662,0,0),boxR11),((380,1662,9,0),boxR12),((380,1666,1,0),boxR13),((380,2096,4,0),boxR14),((380,2113,1,0),boxR15)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 380 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 380 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (380,224,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit
theorem geometryR01RRLLL : EfficientHigh.check ruleR01RRLLL boxR01RRLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLL boxR01RRLLL).symm.trans geometryR01RRLLL) hit
theorem geometryR01RRLLRL : EfficientHigh.check ruleR01RRLLRL boxR01RRLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRL boxR01RRLLRL).symm.trans geometryR01RRLLRL) hit
theorem geometryR01RRLLRRL : EfficientHigh.check ruleR01RRLLRRL boxR01RRLLRRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRL boxR01RRLLRRL).symm.trans geometryR01RRLLRRL) hit
theorem geometryR01RRLLRRR : EfficientHigh.check ruleR01RRLLRRR boxR01RRLLRRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLLRRR boxR01RRLLRRR).symm.trans geometryR01RRLLRRR) hit
theorem areaR01RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLRR 1 hit with left | right
  · exact areaR01RRLLRRL p w left
  · exact areaR01RRLLRRR p w right
theorem areaR01RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLLR 0 hit with left | right
  · exact areaR01RRLLRL p w left
  · exact areaR01RRLLRR p w right
theorem areaR01RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRLL 0 hit with left | right
  · exact areaR01RRLLL p w left
  · exact areaR01RRLLR p w right
theorem geometryR01RRLR : EfficientHigh.check ruleR01RRLR boxR01RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRLR boxR01RRLR).symm.trans geometryR01RRLR) hit
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRL 2 hit with left | right
  · exact areaR01RRLL p w left
  · exact areaR01RRLR p w right
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (380,355,3,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (380,355,6,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (380,355,7,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (380,355,9,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (380,415,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (380,429,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (380,1304,2,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit
theorem source_R08 : stationaryView.lookup (380,1349,0,0) = some boxR08 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 8 rfl
theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit
theorem source_R09 : stationaryView.lookup (380,1349,1,0) = some boxR09 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 9 rfl
theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit
theorem source_R10 : stationaryView.lookup (380,1661,1,0) = some boxR10 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 10 rfl
theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit
theorem source_R11 : stationaryView.lookup (380,1662,0,0) = some boxR11 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 11 rfl
theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit
theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit
theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit
theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 23 rfl
theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit
theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 3 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right
theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 24 rfl
theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit
theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right
theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right
theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right
theorem source_R12 : stationaryView.lookup (380,1662,9,0) = some boxR12 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 12 rfl
theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := CloudMiddle.rule_of_checkRules batchRulesOK 25 rfl
theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit
theorem source_R13 : stationaryView.lookup (380,1666,1,0) = some boxR13 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 13 rfl
theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := CloudMiddle.rule_of_checkRules batchRulesOK 26 rfl
theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit
theorem source_R14 : stationaryView.lookup (380,2096,4,0) = some boxR14 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 14 rfl
theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := CloudMiddle.rule_of_checkRules batchRulesOK 27 rfl
theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit
theorem source_R15 : stationaryView.lookup (380,2113,1,0) = some boxR15 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 15 rfl
end FifthStrict.CloudMiddle.LateFirstP0380B001
