// Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
#pragma once
#include "routing/config/config.hpp"
#include "routing/core/geometry.hpp"
#include "routing/core/types.hpp"

namespace routing {

struct Envelope {
 int x0,x1,y0,y1;
 double overlap=0;
 vector<unsigned char> pinDistance;
};

inline vector<Envelope> envelopes;

inline vector<int> rim;

// Scale the pilot's preference between equal physical layer orientations by
// the local transverse demand and by distance from the edge of the XY grid.
inline vector<array<unsigned char,2>> turnRelief;

inline const int pilotRule=clamp(config.PILOTRULE,0,2);

// Integrate the unavoidable wire outside the two fastest layers at each
// cut. Pressure in both directions makes relaxing fixed tracks relevant.
inline const bool coreRelief=config.CORERELIEF!=0;

inline const int cutPilot=clamp(config.CUTPILOT,0,1);

inline const int pilotPercent=clamp(config.PILOTPCT,0,300);

inline int pilotStrength=256;

void measurePilotPressure();

inline const int raceCut=clamp(config.RACECUT,0,119);

inline vector<vector<Ptr>> options;

void prepareGeometry();

// A compressed 3D grid retains every terminal coordinate and every routing
// layer. Optimise the binary sink partition as well as its split locations.
// Each segment carries its actual sink count and pays a single footprint fee.
inline vector<vector<Group>> spatialTopology;

vector<Group> spatialPlan(const Net &net);

vector<Waypoint> planNet(const Net&net);

} // namespace routing
